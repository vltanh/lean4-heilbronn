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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmmh

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmmhh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmmhh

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

def splitBox : Box := [((30973/250000),(71813/125000)), ((61817/500000),(263459/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(437127/500000)), ((606021/1000000),(437127/500000)), ((650291/1000000),(219027/250000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((773077/1000000),1), ((134689/1000000),(528219/1000000)), ((61817/500000),(101271/200000)), ((367867/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28717708689/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3111787439/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-71380601/3125000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((56384949381/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((5776828707/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139637390269/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18186544917/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-23230632097/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((784609169/40000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((38375123479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((335802630281/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (13124928479/50000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨145, false, (273565207759/500000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨138, false, (665279960331/1000000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨358, false, (393979/1000000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨128, false, (416548545687/500000000000)⟩, ⟨259, false, (37531/50000)⟩, ⟨125, false, (25975682759/31250000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (218969695641/250000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨235, false, (37531/50000)⟩, ⟨49, false, (209736461253/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨34, false, (1673123273/2000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (121641105101/1000000000000)⟩, ⟨134, true, (226434792241/500000000000)⟩, ⟨345, true, (62873/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (139637390269/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (161907223629/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (58830691007/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (61078665071/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((61078665071/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (85343766907/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((85343766907/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (13124928479/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((13124928479/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (200119027727/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((200119027727/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (1154756791/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((1154756791/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (92810513407/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((92810513407/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (273565207759/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((273565207759/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (635012591391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((635012591391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (665279960331/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((665279960331/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (393979/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((393979/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (407853882149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((407853882149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (216245605509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((216245605509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438183/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438183/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (513546066167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((513546066167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (416548545687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((416548545687/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25975682759/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25975682759/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438183/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438183/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (288047921639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((288047921639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218969695641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218969695641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (335802630281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((335802630281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (209736461253/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((209736461253/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (109290863603/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((109290863603/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1673123273/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1673123273/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (56878160031/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((56878160031/100000000000))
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
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (121641105101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-121641105101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (226434792241/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-226434792241/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62873/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62873/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (139637390269/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139637390269/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265651978997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265651978997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (161907223629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-161907223629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (58830691007/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-58830691007/500000000000))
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [97, 90, 72], ⟨25, true, (303661/1000000)⟩⟩, ⟨.polynomial 1, [73, 70, 42], ⟨125, true, (232637/500000)⟩⟩, ⟨.polynomial 2, [64, 53, 45], ⟨349, true, (307641/1000000)⟩⟩, ⟨.polynomial 3, [104, 95, 102, 99, 34], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [104, 72, 103, 78, 25], ⟨29, true, (6457/62500)⟩⟩, ⟨.polynomial 5, [86, 79, 85, 80, 19], ⟨234, true, (51627/500000)⟩⟩, ⟨.polynomial 6, [83, 76, 80, 79, 28], ⟨269, true, (26947/200000)⟩⟩, ⟨.polynomial 7, [103, 68, 101, 71, 36], ⟨358, true, (7443/62500)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (7443/62500)⟩, ⟨269, true, (26947/200000)⟩, ⟨234, true, (51627/500000)⟩, ⟨29, true, (6457/62500)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (307641/1000000)⟩, ⟨125, true, (232637/500000)⟩, ⟨25, true, (303661/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [102, 5, 101, 69, 37], ⟨389, true, (8351/62500)⟩⟩, ⟨.polynomial 9, [69, 61, 68, 67, 16], ⟨356, true, (142499/1000000)⟩⟩, ⟨.polynomial 10, [4, 52, 84, 71, 22], ⟨248, true, (2861/25000)⟩⟩, ⟨.polynomial 11, [89, 53, 0, 56, 30], ⟨148, true, (205579/1000000)⟩⟩, ⟨.polynomial 12, [108, 84, 102, 96, 43], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [109, 53, 105, 72, 24], ⟨59, true, (6469/62500)⟩⟩, ⟨.polynomial 14, [113, 59, 100, 92, 29], ⟨14, true, (146741/1000000)⟩⟩, ⟨.polynomial 15, [11, 55, 101, 75, 22], ⟨15, true, (117173/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (117173/1000000)⟩, ⟨14, true, (146741/1000000)⟩, ⟨59, true, (6469/62500)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (205579/1000000)⟩, ⟨248, true, (2861/25000)⟩, ⟨356, true, (142499/1000000)⟩, ⟨389, true, (8351/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 49, 81, 59, 20], ⟨279, true, (28087/200000)⟩⟩, ⟨.polynomial 17, [111, 65, 106, 78, 27], ⟨48, true, (17787/125000)⟩⟩, ⟨.polynomial 18, [13, 63, 104, 92, 43], ⟨129, true, (111289/1000000)⟩⟩, ⟨.polynomial 19, [97, 104, 7, 117, 8, 107, 35], ⟨46, true, (47517/500000)⟩⟩, ⟨.polynomial 20, [65, 118, 1, 0, 94, 108, 41], ⟨69, true, (115387/1000000)⟩⟩, ⟨.polynomial 21, [10, 0, 63, 119, 95, 106, 35], ⟨46, true, (59161/500000)⟩⟩, ⟨.polynomial 22, [101, 107, 95, 4, 99, 111, 52], ⟨456, true, (121831/1000000)⟩⟩, ⟨.polynomial 23, [81, 95, 77, 21, 80, 96, 47], ⟨167, true, (12967/125000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (12967/125000)⟩, ⟨456, true, (121831/1000000)⟩, ⟨46, true, (59161/500000)⟩, ⟨69, true, (115387/1000000)⟩, ⟨46, true, (47517/500000)⟩, ⟨129, true, (111289/1000000)⟩, ⟨48, true, (17787/125000)⟩, ⟨279, true, (28087/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 94, 76, 22, 79, 97, 48], ⟨169, true, (126781/1000000)⟩⟩, ⟨.polynomial 25, [58, 104, 67, 97, 68, 96, 42], ⟨478, true, (51851/500000)⟩⟩, ⟨.polynomial 26, [11, 13, 72, 122, 113, 90, 37], ⟨47, true, (109213/1000000)⟩⟩, ⟨.polynomial 27, [118, 82, 65, 23, 13, 85, 38], ⟨69, true, (66949/500000)⟩⟩, ⟨.polynomial 28, [16, 80, 70, 86, 73, 81, 28], ⟨346, true, (14533/125000)⟩⟩, ⟨.polynomial 29, [75, 20, 63, 90, 72, 85, 34], ⟨378, true, (101329/1000000)⟩⟩, ⟨.polynomial 30, [29, 76, 102, 15, 120, 108, 36], ⟨27, true, (41717/250000)⟩⟩, ⟨.polynomial 31, [129, 19, 97, 16, 116, 109, 61], ⟨146, true, (144479/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (144479/1000000)⟩, ⟨27, true, (41717/250000)⟩, ⟨378, true, (101329/1000000)⟩, ⟨346, true, (14533/125000)⟩, ⟨69, true, (66949/500000)⟩, ⟨47, true, (109213/1000000)⟩, ⟨478, true, (51851/500000)⟩, ⟨169, true, (126781/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨146, true, (144479/1000000)⟩, ⟨27, true, (41717/250000)⟩, ⟨378, true, (101329/1000000)⟩, ⟨346, true, (14533/125000)⟩, ⟨69, true, (66949/500000)⟩, ⟨47, true, (109213/1000000)⟩, ⟨478, true, (51851/500000)⟩, ⟨169, true, (126781/1000000)⟩, ⟨167, true, (12967/125000)⟩, ⟨456, true, (121831/1000000)⟩, ⟨46, true, (59161/500000)⟩, ⟨129, true, (111289/1000000)⟩, ⟨279, true, (28087/200000)⟩, ⟨15, true, (117173/1000000)⟩, ⟨14, true, (146741/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (205579/1000000)⟩, ⟨356, true, (142499/1000000)⟩, ⟨389, true, (8351/62500)⟩, ⟨358, true, (7443/62500)⟩, ⟨269, true, (26947/200000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (13124928479/50000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨145, false, (273565207759/500000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨138, false, (665279960331/1000000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨125, false, (25975682759/31250000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (218969695641/250000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨49, false, (209736461253/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226434792241/500000000000)⟩, ⟨345, true, (62873/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (139637390269/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 90, 92, 93, 95, 96, 97, 98, 99, 101, 104, 105, 106, 108, 109, 110, 113, 114, 115, 117, 118, 119, 122, 123, 126, 127, 128, 130, 131, 133] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [92, 61, 55, 14, 91, 0, 28], ⟨67, true, (24231/250000)⟩⟩, ⟨.polynomial 33, [3, 57, 51, 72, 19, 58, 26], ⟨379, true, (4317/40000)⟩⟩, ⟨.polynomial 34, [86, 90, 16, 78, 99, 61, 51], ⟨168, true, (103923/1000000)⟩⟩, ⟨.polynomial 35, [87, 53, 63, 78, 14, 9, 41], ⟨178, true, (158373/1000000)⟩⟩, ⟨.polynomial 36, [99, 55, 17, 2, 25, 57, 36], ⟨79, true, (99573/1000000)⟩⟩, ⟨.polynomial 37, [76, 55, 74, 58, 24, 56, 30], ⟨379, true, (126879/1000000)⟩⟩, ⟨.polynomial 38, [7, 97, 85], ⟨25, true, (88217/250000)⟩⟩, ⟨.polynomial 39, [101, 11, 73], ⟨39, true, (159949/500000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (159949/500000)⟩, ⟨25, true, (88217/250000)⟩, ⟨379, true, (126879/1000000)⟩, ⟨79, true, (99573/1000000)⟩, ⟨178, true, (158373/1000000)⟩, ⟨168, true, (103923/1000000)⟩, ⟨379, true, (4317/40000)⟩, ⟨67, true, (24231/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 99, 72], ⟨45, true, (295213/1000000)⟩⟩, ⟨.polynomial 41, [14, 4, 67], ⟨49, true, (150893/500000)⟩⟩, ⟨.polynomial 42, [101, 9, 65], ⟨56, true, (70731/250000)⟩⟩, ⟨.polynomial 43, [98, 91, 28], ⟨235, true, (328499/1000000)⟩⟩, ⟨.polynomial 44, [95, 92, 21], ⟨245, true, (307831/1000000)⟩⟩, ⟨.polynomial 45, [92, 25, 66], ⟨259, true, (65287/200000)⟩⟩, ⟨.polynomial 46, [29, 8, 67], ⟨359, true, (175511/500000)⟩⟩, ⟨.polynomial 47, [85, 83, 23], ⟨137, true, (36217/125000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (36217/125000)⟩, ⟨359, true, (175511/500000)⟩, ⟨259, true, (65287/200000)⟩, ⟨245, true, (307831/1000000)⟩, ⟨235, true, (328499/1000000)⟩, ⟨56, true, (70731/250000)⟩, ⟨49, true, (150893/500000)⟩, ⟨45, true, (295213/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [86, 83, 13], ⟨138, true, (289923/1000000)⟩⟩, ⟨.polynomial 49, [87, 83, 24], ⟨139, true, (312781/1000000)⟩⟩, ⟨.polynomial 50, [24, 76, 68], ⟨489, true, (144851/500000)⟩⟩, ⟨.polynomial 51, [76, 74, 27], ⟨156, true, (36217/125000)⟩⟩, ⟨.polynomial 52, [77, 74, 16], ⟨158, true, (344373/1000000)⟩⟩, ⟨.polynomial 53, [7, 69], ⟨59, true, (53129/500000)⟩⟩, ⟨.polynomial 54, [108, 61], ⟨234, true, (60941/500000)⟩⟩, ⟨.polynomial 55, [36], ⟨13, true, (117173/1000000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (117173/1000000)⟩, ⟨234, true, (60941/500000)⟩, ⟨59, true, (53129/500000)⟩, ⟨158, true, (344373/1000000)⟩, ⟨156, true, (36217/125000)⟩, ⟨489, true, (144851/500000)⟩, ⟨139, true, (312781/1000000)⟩, ⟨138, true, (289923/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [89], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 57, [96], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [75, 109, 36, 122, 74, 70], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 110, 37, 123, 120, 112, 99], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 107, 119, 29, 123, 16], ⟨357, true, (27563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [76, 105, 117, 125, 20, 16, 92], ⟨456, true, (161189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 106, 118, 126, 44, 114, 46], ⟨146, true, (5481/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 107, 119, 127, 36, 113, 37], ⟨467, true, (26653/200000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (26653/200000)⟩, ⟨146, true, (5481/25000)⟩, ⟨456, true, (161189/1000000)⟩, ⟨357, true, (27563/200000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 108, 120, 128, 22, 113, 13], ⟨469, true, (357783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 50, 22, 127, 122, 15, 89], ⟨169, true, (1313/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 6, 122, 128, 124, 18, 30], ⟨167, true, (137607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 99, 126, 40, 124, 95, 91], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 91, 35, 127, 129, 55, 8], ⟨378, true, (17913/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [79, 103, 57, 124, 112, 0, 87], ⟨678, true, (62537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [79, 8, 118, 121, 135, 52, 51], ⟨16, true, (103789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [76, 96, 117, 118, 16, 113, 112], ⟨347, true, (40053/250000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (40053/250000)⟩, ⟨16, true, (103789/1000000)⟩, ⟨678, true, (62537/500000)⟩, ⟨378, true, (17913/125000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (137607/1000000)⟩, ⟨169, true, (1313/8000)⟩, ⟨469, true, (357783/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (40053/250000)⟩, ⟨16, true, (103789/1000000)⟩, ⟨678, true, (62537/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (137607/1000000)⟩, ⟨169, true, (1313/8000)⟩, ⟨469, true, (357783/1000000)⟩, ⟨467, true, (26653/200000)⟩, ⟨146, true, (5481/25000)⟩, ⟨456, true, (161189/1000000)⟩, ⟨357, true, (27563/200000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (117173/1000000)⟩, ⟨234, true, (60941/500000)⟩, ⟨59, true, (53129/500000)⟩, ⟨158, true, (344373/1000000)⟩, ⟨156, true, (36217/125000)⟩, ⟨489, true, (144851/500000)⟩, ⟨139, true, (312781/1000000)⟩, ⟨138, true, (289923/1000000)⟩, ⟨137, true, (36217/125000)⟩, ⟨359, true, (175511/500000)⟩, ⟨56, true, (70731/250000)⟩, ⟨39, true, (159949/500000)⟩, ⟨25, true, (88217/250000)⟩, ⟨379, true, (126879/1000000)⟩, ⟨168, true, (103923/1000000)⟩, ⟨346, true, (14533/125000)⟩, ⟨46, true, (59161/500000)⟩, ⟨129, true, (111289/1000000)⟩, ⟨15, true, (117173/1000000)⟩, ⟨14, true, (146741/1000000)⟩, ⟨148, true, (205579/1000000)⟩, ⟨356, true, (142499/1000000)⟩, ⟨358, true, (7443/62500)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (13124928479/50000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨145, false, (273565207759/500000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨138, false, (665279960331/1000000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨124, false, (218969695641/250000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨49, false, (209736461253/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62873/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 32, 33, 34, 37, 43, 50, 51, 53, 54, 56, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 110, 111, 112, 114, 116, 117, 119, 120, 123, 124, 125, 127, 128, 129, 131, 133, 135, 137, 138] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 8, 76, 29, 12, 43], ⟨456, false, (100809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 70, 28, 1, 15, 34, 90], ⟨17, true, (20823/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [49, 20, 78, 37, 96, 28, 95], ⟨26, true, (120643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 71, 25, 13, 97, 29, 96], ⟨27, true, (89561/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [49, 32, 15, 80, 31, 7, 66], ⟨679, true, (102741/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [49, 10, 80, 81, 63, 37, 21], ⟨56, false, (585457/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 11, 81, 82, 83, 29], ⟨356, true, (153047/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 12, 82, 83, 85, 41, 26], ⟨468, true, (27659/200000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (27659/200000)⟩, ⟨356, true, (153047/1000000)⟩, ⟨56, false, (585457/1000000)⟩, ⟨679, true, (102741/1000000)⟩, ⟨27, true, (89561/500000)⟩, ⟨26, true, (120643/1000000)⟩, ⟨17, true, (20823/200000)⟩, ⟨456, false, (100809/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [52, 13, 83, 84, 44, 25, 71], ⟨568, true, (175501/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [53, 14, 84, 85, 55, 48], ⟨569, false, (284601/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 78, 80, 83, 40, 34, 11], ⟨67, true, (34177/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 6, 75, 77, 83, 3, 30], ⟨478, true, (132539/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 74, 76, 77, 104, 103, 37], ⟨37, true, (341099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 75, 77, 78, 90, 34, 33], ⟨137, true, (348077/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 76, 78, 79, 7, 25, 89], ⟨367, true, (104593/1000000)⟩⟩, ⟨.polynomial 58, [107, 72], ⟨58, true, (400129/1000000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (400129/1000000)⟩, ⟨367, true, (104593/1000000)⟩, ⟨137, true, (348077/1000000)⟩, ⟨37, true, (341099/1000000)⟩, ⟨478, true, (132539/1000000)⟩, ⟨67, true, (34177/250000)⟩, ⟨569, false, (284601/500000)⟩, ⟨568, true, (175501/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [1, 82], ⟨35, true, (704443/1000000)⟩⟩, ⟨.polynomial 60, [98, 12], ⟨249, true, (702591/1000000)⟩⟩, ⟨.polynomial 61, [3, 84], ⟨135, true, (704443/1000000)⟩⟩, ⟨.polynomial 62, [16, 49, 103], ⟨24, true, (66393/200000)⟩⟩, ⟨.polynomial 0, [16, 110, 102], ⟨25, true, (182561/500000)⟩⟩, ⟨.polynomial 63, [111, 10, 87], ⟨56, true, (80677/250000)⟩⟩, ⟨.polynomial 64, [109, 105, 15], ⟨235, true, (339047/1000000)⟩⟩, ⟨.polynomial 65, [107, 106, 32], ⟨245, true, (347189/1000000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (347189/1000000)⟩, ⟨235, true, (339047/1000000)⟩, ⟨56, true, (80677/250000)⟩, ⟨25, true, (182561/500000)⟩, ⟨24, true, (66393/200000)⟩, ⟨135, true, (704443/1000000)⟩, ⟨249, true, (702591/1000000)⟩, ⟨35, true, (704443/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [108, 105, 31], ⟨247, true, (63853/200000)⟩⟩, ⟨.polynomial 67, [106, 105, 27], ⟨278, true, (155537/500000)⟩⟩, ⟨.polynomial 68, [36, 53, 90], ⟨359, true, (178847/500000)⟩⟩, ⟨.polynomial 69, [103, 38, 55], ⟨138, true, (19687/62500)⟩⟩, ⟨.polynomial 70, [104, 103, 33], ⟨139, true, (2801/8000)⟩⟩, ⟨.polynomial 71, [99, 98, 32], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 72, [18, 99, 92], ⟨489, true, (318539/1000000)⟩⟩, ⟨.polynomial 73, [97, 95, 26], ⟨569, true, (288741/1000000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (288741/1000000)⟩, ⟨489, true, (318539/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (2801/8000)⟩, ⟨138, true, (19687/62500)⟩, ⟨359, true, (178847/500000)⟩, ⟨278, true, (155537/500000)⟩, ⟨247, true, (63853/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, true, (288741/1000000)⟩, ⟨489, true, (318539/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (2801/8000)⟩, ⟨138, true, (19687/62500)⟩, ⟨359, true, (178847/500000)⟩, ⟨278, true, (155537/500000)⟩, ⟨247, true, (63853/200000)⟩, ⟨245, true, (347189/1000000)⟩, ⟨235, true, (339047/1000000)⟩, ⟨56, true, (80677/250000)⟩, ⟨25, true, (182561/500000)⟩, ⟨24, true, (66393/200000)⟩, ⟨135, true, (704443/1000000)⟩, ⟨249, true, (702591/1000000)⟩, ⟨35, true, (704443/1000000)⟩, ⟨58, true, (400129/1000000)⟩, ⟨137, true, (348077/1000000)⟩, ⟨37, true, (341099/1000000)⟩, ⟨478, true, (132539/1000000)⟩, ⟨67, true, (34177/250000)⟩, ⟨569, false, (284601/500000)⟩, ⟨568, true, (175501/1000000)⟩, ⟨468, true, (27659/200000)⟩, ⟨356, true, (153047/1000000)⟩, ⟨56, false, (585457/1000000)⟩, ⟨27, true, (89561/500000)⟩, ⟨26, true, (120643/1000000)⟩, ⟨17, true, (20823/200000)⟩, ⟨456, false, (100809/250000)⟩, ⟨16, true, (103789/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (137607/1000000)⟩, ⟨169, true, (1313/8000)⟩, ⟨469, true, (357783/1000000)⟩, ⟨146, true, (5481/25000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (117173/1000000)⟩, ⟨234, true, (60941/500000)⟩, ⟨379, true, (126879/1000000)⟩, ⟨46, true, (59161/500000)⟩, ⟨129, true, (111289/1000000)⟩, ⟨15, true, (117173/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨124, false, (218969695641/250000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨49, false, (209736461253/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62873/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 35, 36, 37, 38, 40, 43, 44, 45, 46, 47, 59, 62, 63, 64, 69, 70, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [12, 43, 90, 14, 57], ⟨29, true, (116779/1000000)⟩⟩, ⟨.polynomial 74, [16, 78, 40, 25, 52], ⟨36, true, (11931/125000)⟩⟩, ⟨.polynomial 75, [81, 6, 80, 15, 40], ⟨358, true, (729/5000)⟩⟩, ⟨.polynomial 9, [16, 79, 8, 80, 53], ⟨356, true, (155553/1000000)⟩⟩, ⟨.polynomial 76, [44, 77, 12, 82, 41], ⟨248, true, (891/6250)⟩⟩, ⟨.polynomial 11, [89, 6, 0, 7, 61], ⟨148, true, (12129/50000)⟩⟩, ⟨.polynomial 12, [21, 87, 95, 15, 70], ⟨357, true, (35161/250000)⟩⟩, ⟨.polynomial 77, [51, 0, 96, 20, 69], ⟨157, true, (46893/500000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (46893/500000)⟩, ⟨357, true, (35161/250000)⟩, ⟨148, true, (12129/50000)⟩, ⟨248, true, (891/6250)⟩, ⟨356, true, (155553/1000000)⟩, ⟨358, true, (729/5000)⟩, ⟨36, true, (11931/125000)⟩, ⟨29, true, (116779/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [21, 81, 5, 83, 55], ⟨345, true, (6633/50000)⟩⟩, ⟨.polynomial 14, [99, 11, 97, 93, 64], ⟨14, true, (1891/12500)⟩⟩, ⟨.polynomial 15, [49, 79, 98, 23, 60], ⟨15, true, (15041/125000)⟩⟩, ⟨.polynomial 79, [94, 11, 93, 45, 40], ⟨269, true, (14911/100000)⟩⟩, ⟨.polynomial 16, [19, 78, 18, 82, 60], ⟨279, true, (158641/1000000)⟩⟩, ⟨.polynomial 18, [12, 15, 101, 27, 72], ⟨129, true, (12021/100000)⟩⟩, ⟨.polynomial 20, [16, 41, 0, 56, 28, 44, 71], ⟨69, true, (2209/15625)⟩⟩, ⟨.polynomial 21, [10, 0, 16, 42, 29, 102, 69], ⟨46, true, (141407/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (141407/1000000)⟩, ⟨69, true, (2209/15625)⟩, ⟨129, true, (12021/100000)⟩, ⟨279, true, (158641/1000000)⟩, ⟨269, true, (14911/100000)⟩, ⟨15, true, (15041/125000)⟩, ⟨14, true, (1891/12500)⟩, ⟨345, true, (6633/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [85, 14, 19, 26, 21, 46, 67], ⟨69, true, (181857/1000000)⟩⟩, ⟨.polynomial 81, [90, 103, 14, 100, 95, 99, 54], ⟨268, true, (100841/1000000)⟩⟩, ⟨.polynomial 26, [8, 11, 89, 33, 46, 9, 69], ⟨47, true, (115071/1000000)⟩⟩, ⟨.polynomial 28, [13, 95, 20, 96, 21, 55, 64], ⟨346, true, (28843/200000)⟩⟩, ⟨.polynomial 82, [33, 107, 9, 56, 59, 42, 82], ⟨168, true, (28677/250000)⟩⟩, ⟨.polynomial 83, [12, 0, 96, 57, 34, 44, 59], ⟨568, true, (201913/1000000)⟩⟩, ⟨.polynomial 84, [16, 98, 26, 56, 100, 55, 60], ⟨689, true, (3262/15625)⟩⟩, ⟨.polynomial 35, [107, 89, 25, 29, 9, 42, 79], ⟨178, true, (91247/500000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (91247/500000)⟩, ⟨689, true, (3262/15625)⟩, ⟨568, true, (201913/1000000)⟩, ⟨168, true, (28677/250000)⟩, ⟨346, true, (28843/200000)⟩, ⟨47, true, (115071/1000000)⟩, ⟨268, true, (100841/1000000)⟩, ⟨69, true, (181857/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [39, 55, 13, 65, 63, 91, 75], ⟨79, true, (125063/1000000)⟩⟩, ⟨.polynomial 37, [38, 91, 29, 92, 22, 56, 72], ⟨379, true, (17493/125000)⟩⟩, ⟨.polynomial 85, [53, 10, 109], ⟨24, true, (7101/20000)⟩⟩, ⟨.polynomial 86, [25, 11, 7], ⟨34, true, (38107/100000)⟩⟩, ⟨.polynomial 87, [26, 115, 64], ⟨38, true, (306517/1000000)⟩⟩, ⟨.polynomial 39, [27, 12, 105], ⟨39, true, (74061/200000)⟩⟩, ⟨.polynomial 40, [11, 119, 104], ⟨45, true, (301071/1000000)⟩⟩, ⟨.polynomial 41, [12, 6, 101], ⟨49, true, (166567/500000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (166567/500000)⟩, ⟨45, true, (301071/1000000)⟩, ⟨39, true, (74061/200000)⟩, ⟨38, true, (306517/1000000)⟩, ⟨34, true, (38107/100000)⟩, ⟨24, true, (7101/20000)⟩, ⟨379, true, (17493/125000)⟩, ⟨79, true, (125063/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨49, true, (166567/500000)⟩, ⟨45, true, (301071/1000000)⟩, ⟨39, true, (74061/200000)⟩, ⟨38, true, (306517/1000000)⟩, ⟨34, true, (38107/100000)⟩, ⟨24, true, (7101/20000)⟩, ⟨379, true, (17493/125000)⟩, ⟨79, true, (125063/1000000)⟩, ⟨178, true, (91247/500000)⟩, ⟨689, true, (3262/15625)⟩, ⟨568, true, (201913/1000000)⟩, ⟨168, true, (28677/250000)⟩, ⟨346, true, (28843/200000)⟩, ⟨47, true, (115071/1000000)⟩, ⟨268, true, (100841/1000000)⟩, ⟨69, true, (181857/1000000)⟩, ⟨46, true, (141407/1000000)⟩, ⟨279, true, (158641/1000000)⟩, ⟨269, true, (14911/100000)⟩, ⟨15, true, (15041/125000)⟩, ⟨14, true, (1891/12500)⟩, ⟨345, true, (6633/50000)⟩, ⟨157, true, (46893/500000)⟩, ⟨357, true, (35161/250000)⟩, ⟨148, true, (12129/50000)⟩, ⟨248, true, (891/6250)⟩, ⟨356, true, (155553/1000000)⟩, ⟨36, true, (11931/125000)⟩, ⟨489, true, (318539/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (2801/8000)⟩, ⟨247, true, (63853/200000)⟩, ⟨245, true, (347189/1000000)⟩, ⟨56, true, (80677/250000)⟩, ⟨25, true, (182561/500000)⟩, ⟨135, true, (704443/1000000)⟩, ⟨249, true, (702591/1000000)⟩, ⟨35, true, (704443/1000000)⟩, ⟨58, true, (400129/1000000)⟩, ⟨137, true, (348077/1000000)⟩, ⟨37, true, (341099/1000000)⟩, ⟨478, true, (132539/1000000)⟩, ⟨67, true, (34177/250000)⟩, ⟨569, false, (284601/500000)⟩, ⟨56, false, (585457/1000000)⟩, ⟨27, true, (89561/500000)⟩, ⟨26, true, (120643/1000000)⟩, ⟨17, true, (20823/200000)⟩, ⟨167, true, (137607/1000000)⟩, ⟨146, true, (5481/25000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 39, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 57, 58, 59, 60, 64, 67, 68, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [86, 82, 26], ⟨235, true, (341553/1000000)⟩⟩, ⟨.polynomial 88, [87, 19, 78], ⟨239, true, (33511/100000)⟩⟩, ⟨.polynomial 89, [84, 16, 12], ⟨258, true, (197877/500000)⟩⟩, ⟨.polynomial 90, [15, 81, 52], ⟨134, true, (91291/200000)⟩⟩, ⟨.polynomial 46, [27, 10, 73], ⟨359, true, (93397/250000)⟩⟩, ⟨.polynomial 48, [83, 55, 16], ⟨138, true, (325777/1000000)⟩⟩, ⟨.polynomial 91, [82, 79, 28], ⟨145, true, (139893/500000)⟩⟩, ⟨.polynomial 51, [29, 77, 55], ⟨156, true, (324393/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (324393/1000000)⟩, ⟨145, true, (139893/500000)⟩, ⟨138, true, (325777/1000000)⟩, ⟨359, true, (93397/250000)⟩, ⟨134, true, (91291/200000)⟩, ⟨258, true, (197877/500000)⟩, ⟨239, true, (33511/100000)⟩, ⟨235, true, (341553/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [27], ⟨13, true, (15041/125000)⟩⟩, ⟨.polynomial 56, [2], ⟨134, false, (360107/500000)⟩⟩, ⟨.polynomial 56, [6], ⟨145, false, (108709/200000)⟩⟩, ⟨.polynomial 57, [32], ⟨135, false, (43367/50000)⟩⟩, ⟨.polynomial 57, [47], ⟨345, false, (295557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 96, 29, 59, 16, 98, 92], ⟨368, true, (60889/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 95, 103, 59, 51, 13], ⟨357, true, (70491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 96, 104, 60, 53, 12], ⟨578, true, (107271/1000000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (107271/1000000)⟩, ⟨357, true, (70491/500000)⟩, ⟨368, true, (60889/500000)⟩, ⟨345, false, (295557/1000000)⟩, ⟨135, false, (43367/50000)⟩, ⟨145, false, (108709/200000)⟩, ⟨134, false, (360107/500000)⟩, ⟨13, true, (15041/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 30, 103, 62, 17, 48, 91], ⟨456, true, (171451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 31, 104, 63, 37, 101, 41], ⟨146, true, (116391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 32, 105, 64, 31, 49, 59], ⟨467, true, (152163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 33, 106, 65, 19, 55, 47], ⟨469, true, (383921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 34, 107, 66, 27, 37, 88], ⟨679, true, (109417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 47, 54, 48, 109, 51, 92], ⟨169, true, (18791/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 7, 111, 62, 41, 57], ⟨157, true, (4717/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 9, 110, 50, 70, 62, 31], ⟨167, true, (39831/250000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (39831/250000)⟩, ⟨157, true, (4717/50000)⟩, ⟨169, true, (18791/100000)⟩, ⟨679, true, (109417/1000000)⟩, ⟨469, true, (383921/1000000)⟩, ⟨467, true, (152163/1000000)⟩, ⟨146, true, (116391/500000)⟩, ⟨456, true, (171451/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [86, 100, 113, 37, 112, 53, 95], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [69, 95, 67, 114, 29, 46, 37], ⟨347, true, (34791/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [87, 9, 108, 109, 116, 46, 45], ⟨16, true, (52427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 105, 39, 118, 32, 117], ⟨26, true, (63419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [84, 100, 34, 2, 19, 48, 116], ⟨17, true, (53057/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 21, 107, 55, 16, 18], ⟨456, false, (196257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 7, 69, 15, 121, 64, 120], ⟨27, true, (101103/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [86, 9, 108, 109, 66, 26], ⟨356, true, (157881/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (157881/1000000)⟩, ⟨27, true, (101103/500000)⟩, ⟨456, false, (196257/500000)⟩, ⟨17, true, (53057/500000)⟩, ⟨26, true, (63419/500000)⟩, ⟨16, true, (52427/500000)⟩, ⟨347, true, (34791/200000)⟩, ⟨179, true, (15181/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨356, true, (157881/1000000)⟩, ⟨27, true, (101103/500000)⟩, ⟨456, false, (196257/500000)⟩, ⟨17, true, (53057/500000)⟩, ⟨26, true, (63419/500000)⟩, ⟨16, true, (52427/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (39831/250000)⟩, ⟨157, true, (4717/50000)⟩, ⟨169, true, (18791/100000)⟩, ⟨679, true, (109417/1000000)⟩, ⟨469, true, (383921/1000000)⟩, ⟨467, true, (152163/1000000)⟩, ⟨146, true, (116391/500000)⟩, ⟨456, true, (171451/1000000)⟩, ⟨578, true, (107271/1000000)⟩, ⟨357, true, (70491/500000)⟩, ⟨368, true, (60889/500000)⟩, ⟨345, false, (295557/1000000)⟩, ⟨135, false, (43367/50000)⟩, ⟨145, false, (108709/200000)⟩, ⟨134, false, (360107/500000)⟩, ⟨13, true, (15041/125000)⟩, ⟨138, true, (325777/1000000)⟩, ⟨134, true, (91291/200000)⟩, ⟨258, true, (197877/500000)⟩, ⟨239, true, (33511/100000)⟩, ⟨39, true, (74061/200000)⟩, ⟨38, true, (306517/1000000)⟩, ⟨379, true, (17493/125000)⟩, ⟨689, true, (3262/15625)⟩, ⟨568, true, (201913/1000000)⟩, ⟨168, true, (28677/250000)⟩, ⟨346, true, (28843/200000)⟩, ⟨268, true, (100841/1000000)⟩, ⟨69, true, (181857/1000000)⟩, ⟨46, true, (141407/1000000)⟩, ⟨15, true, (15041/125000)⟩, ⟨345, true, (6633/50000)⟩, ⟨148, true, (12129/50000)⟩, ⟨248, true, (891/6250)⟩, ⟨489, true, (318539/1000000)⟩, ⟨139, true, (2801/8000)⟩, ⟨56, true, (80677/250000)⟩, ⟨135, true, (704443/1000000)⟩, ⟨35, true, (704443/1000000)⟩, ⟨569, false, (284601/500000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 34, 35, 38, 41, 42, 43, 44, 46, 47, 48, 51, 53, 56, 57, 60, 62, 65, 67, 69, 75, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 9, 71, 72, 73, 39, 41], ⟨468, true, (147937/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [52, 10, 72, 73, 20, 66], ⟨156, false, (59967/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 10, 69, 72, 38, 45, 7], ⟨67, true, (18559/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 9, 69, 70, 2, 35, 33], ⟨678, true, (71127/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 68, 12, 42, 28, 37], ⟨347, true, (184693/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [51, 15, 68, 69, 74, 4, 46], ⟨478, true, (69413/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 68, 69, 21, 51, 34, 33], ⟨37, true, (185371/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 69, 70, 22, 51, 30, 49], ⟨137, true, (190591/500000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (190591/500000)⟩, ⟨37, true, (185371/500000)⟩, ⟨478, true, (69413/500000)⟩, ⟨347, true, (184693/1000000)⟩, ⟨678, true, (71127/500000)⟩, ⟨67, true, (18559/125000)⟩, ⟨156, false, (59967/100000)⟩, ⟨468, true, (147937/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 70, 71, 23, 8, 25, 79], ⟨367, true, (105757/1000000)⟩⟩, ⟨.polynomial 59, [0, 73], ⟨35, true, (705607/1000000)⟩⟩, ⟨.polynomial 60, [84, 20], ⟨249, true, (709267/1000000)⟩⟩, ⟨.polynomial 61, [2, 75], ⟨135, true, (705607/1000000)⟩⟩, ⟨.polynomial 0, [13, 95, 87], ⟨25, true, (194103/500000)⟩⟩, ⟨.polynomial 63, [96, 10, 77], ⟨56, true, (41809/125000)⟩⟩, ⟨.polynomial 64, [94, 90, 14], ⟨235, true, (343881/1000000)⟩⟩, ⟨.polynomial 92, [95, 89, 6], ⟨237, true, (291757/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (291757/1000000)⟩, ⟨235, true, (343881/1000000)⟩, ⟨56, true, (41809/125000)⟩, ⟨25, true, (194103/500000)⟩, ⟨135, true, (705607/1000000)⟩, ⟨249, true, (709267/1000000)⟩, ⟨35, true, (705607/1000000)⟩, ⟨367, true, (105757/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [93, 92, 30], ⟨245, true, (357451/1000000)⟩⟩, ⟨.polynomial 66, [94, 91, 29], ⟨247, true, (338163/1000000)⟩⟩, ⟨.polynomial 67, [92, 52, 14], ⟨278, true, (67219/200000)⟩⟩, ⟨.polynomial 68, [35, 48, 82], ⟨359, true, (186963/500000)⟩⟩, ⟨.polynomial 69, [92, 37, 52], ⟨138, true, (164743/500000)⟩⟩, ⟨.polynomial 70, [93, 92, 30], ⟨139, true, (37391/100000)⟩⟩, ⟨.polynomial 93, [92, 89, 30], ⟨145, true, (14017/50000)⟩⟩, ⟨.polynomial 71, [90, 89, 29], ⟨149, true, (38431/125000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (38431/125000)⟩, ⟨145, true, (14017/50000)⟩, ⟨139, true, (37391/100000)⟩, ⟨138, true, (164743/500000)⟩, ⟨359, true, (186963/500000)⟩, ⟨278, true, (67219/200000)⟩, ⟨247, true, (338163/1000000)⟩, ⟨245, true, (357451/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [18, 90, 86], ⟨489, true, (162413/500000)⟩⟩, ⟨.polynomial 73, [89, 88, 35], ⟨569, true, (295417/1000000)⟩⟩, ⟨.polynomial 5, [105, 15, 52, 66, 79], ⟨234, true, (6489/50000)⟩⟩, ⟨.polynomial 74, [17, 99, 49, 27, 46], ⟨36, true, (97561/1000000)⟩⟩, ⟨.polynomial 75, [66, 7, 101, 16, 49], ⟨358, true, (151803/1000000)⟩⟩, ⟨.polynomial 9, [17, 100, 9, 101, 80], ⟨356, true, (158101/1000000)⟩⟩, ⟨.polynomial 76, [3, 99, 13, 103, 48], ⟨248, true, (4791/31250)⟩⟩, ⟨.polynomial 11, [109, 6, 0, 7, 86], ⟨148, true, (250713/1000000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (250713/1000000)⟩, ⟨248, true, (4791/31250)⟩, ⟨356, true, (158101/1000000)⟩, ⟨358, true, (151803/1000000)⟩, ⟨36, true, (97561/1000000)⟩, ⟨234, true, (6489/50000)⟩, ⟨569, true, (295417/1000000)⟩, ⟨489, true, (162413/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨148, true, (250713/1000000)⟩, ⟨248, true, (4791/31250)⟩, ⟨356, true, (158101/1000000)⟩, ⟨358, true, (151803/1000000)⟩, ⟨36, true, (97561/1000000)⟩, ⟨569, true, (295417/1000000)⟩, ⟨489, true, (162413/500000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (14017/50000)⟩, ⟨139, true, (37391/100000)⟩, ⟨138, true, (164743/500000)⟩, ⟨359, true, (186963/500000)⟩, ⟨278, true, (67219/200000)⟩, ⟨247, true, (338163/1000000)⟩, ⟨245, true, (357451/1000000)⟩, ⟨237, true, (291757/1000000)⟩, ⟨235, true, (343881/1000000)⟩, ⟨56, true, (41809/125000)⟩, ⟨25, true, (194103/500000)⟩, ⟨135, true, (705607/1000000)⟩, ⟨249, true, (709267/1000000)⟩, ⟨35, true, (705607/1000000)⟩, ⟨137, true, (190591/500000)⟩, ⟨37, true, (185371/500000)⟩, ⟨347, true, (184693/1000000)⟩, ⟨468, true, (147937/1000000)⟩, ⟨27, true, (101103/500000)⟩, ⟨456, false, (196257/500000)⟩, ⟨17, true, (53057/500000)⟩, ⟨26, true, (63419/500000)⟩, ⟨16, true, (52427/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (39831/250000)⟩, ⟨169, true, (18791/100000)⟩, ⟨469, true, (383921/1000000)⟩, ⟨146, true, (116391/500000)⟩, ⟨368, true, (60889/500000)⟩, ⟨345, false, (295557/1000000)⟩, ⟨135, false, (43367/50000)⟩, ⟨134, false, (360107/500000)⟩, ⟨13, true, (15041/125000)⟩, ⟨258, true, (197877/500000)⟩, ⟨379, true, (17493/125000)⟩, ⟨568, true, (201913/1000000)⟩, ⟨69, true, (181857/1000000)⟩, ⟨15, true, (15041/125000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 31, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 49, 50, 51, 53, 54, 57, 61, 63, 67, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 94, [13, 6, 1, 65, 54], ⟨478, true, (141609/1000000)⟩⟩, ⟨.polynomial 12, [22, 75, 83, 17, 60], ⟨357, true, (35363/250000)⟩⟩, ⟨.polynomial 77, [47, 0, 84, 21, 59], ⟨157, true, (1477/15625)⟩⟩, ⟨.polynomial 78, [22, 71, 6, 11, 51], ⟨345, true, (135141/1000000)⟩⟩, ⟨.polynomial 14, [87, 11, 85, 81, 57], ⟨14, true, (37973/250000)⟩⟩, ⟨.polynomial 15, [45, 69, 86, 24, 55], ⟨15, true, (120961/1000000)⟩⟩, ⟨.polynomial 79, [82, 11, 81, 40, 33], ⟨269, true, (80479/500000)⟩⟩, ⟨.polynomial 95, [22, 72, 20, 49, 58], ⟨279, true, (172159/1000000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (172159/1000000)⟩, ⟨269, true, (80479/500000)⟩, ⟨15, true, (120961/1000000)⟩, ⟨14, true, (37973/250000)⟩, ⟨345, true, (135141/1000000)⟩, ⟨157, true, (1477/15625)⟩, ⟨357, true, (35363/250000)⟩, ⟨478, true, (141609/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [9, 52, 14, 37, 28, 88, 60], ⟨46, true, (77047/500000)⟩⟩, ⟨.polynomial 80, [73, 13, 18, 26, 20, 39, 47], ⟨69, true, (12491/62500)⟩⟩, ⟨.polynomial 81, [78, 89, 13, 86, 82, 85, 47], ⟨268, true, (106293/1000000)⟩⟩, ⟨.polynomial 26, [6, 9, 77, 32, 39, 7, 49], ⟨47, true, (116963/1000000)⟩⟩, ⟨.polynomial 96, [13, 82, 18, 91, 32, 48, 64], ⟨346, true, (74649/500000)⟩⟩, ⟨.polynomial 97, [87, 19, 25, 80, 54, 78, 67], ⟨578, true, (56067/500000)⟩⟩, ⟨.polynomial 98, [82, 36, 17, 80, 86, 11, 51], ⟨178, true, (197453/1000000)⟩⟩, ⟨.polynomial 82, [34, 95, 9, 51, 55, 58, 72], ⟨168, true, (119699/1000000)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (119699/1000000)⟩, ⟨178, true, (197453/1000000)⟩, ⟨578, true, (56067/500000)⟩, ⟨346, true, (74649/500000)⟩, ⟨47, true, (116963/1000000)⟩, ⟨268, true, (106293/1000000)⟩, ⟨69, true, (12491/62500)⟩, ⟨46, true, (77047/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 83, [12, 0, 24, 52, 35, 41, 55], ⟨568, true, (107399/500000)⟩⟩, ⟨.polynomial 84, [17, 87, 27, 51, 89, 50, 56], ⟨689, true, (58069/250000)⟩⟩, ⟨.polynomial 36, [39, 49, 12, 60, 58, 80, 56], ⟨79, true, (6561/50000)⟩⟩, ⟨.polynomial 37, [38, 80, 29, 81, 22, 50, 67], ⟨379, true, (143289/1000000)⟩⟩, ⟨.polynomial 85, [49, 11, 96], ⟨24, true, (93483/250000)⟩⟩, ⟨.polynomial 87, [25, 101, 57], ⟨38, true, (312339/1000000)⟩⟩, ⟨.polynomial 39, [26, 12, 92], ⟨39, true, (390417/1000000)⟩⟩, ⟨.polynomial 40, [11, 105, 92], ⟨45, true, (302963/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (302963/1000000)⟩, ⟨39, true, (390417/1000000)⟩, ⟨38, true, (312339/1000000)⟩, ⟨24, true, (93483/250000)⟩, ⟨379, true, (143289/1000000)⟩, ⟨79, true, (6561/50000)⟩, ⟨689, true, (58069/250000)⟩, ⟨568, true, (107399/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [12, 5, 89], ⟨49, true, (341183/1000000)⟩⟩, ⟨.polynomial 43, [104, 100, 27], ⟨235, true, (344101/1000000)⟩⟩, ⟨.polynomial 88, [105, 19, 96], ⟨239, true, (173479/500000)⟩⟩, ⟨.polynomial 89, [102, 16, 10], ⟨258, true, (414091/1000000)⟩⟩, ⟨.polynomial 90, [15, 99, 63], ⟨134, true, (11877/25000)⟩⟩, ⟨.polynomial 99, [68, 38, 78], ⟨349, false, (810357/1000000)⟩⟩, ⟨.polynomial 46, [28, 10, 92], ⟨359, true, (377741/1000000)⟩⟩, ⟨.polynomial 48, [102, 67, 15], ⟨138, true, (334477/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (334477/1000000)⟩, ⟨359, true, (377741/1000000)⟩, ⟨349, false, (810357/1000000)⟩, ⟨134, true, (11877/25000)⟩, ⟨258, true, (414091/1000000)⟩, ⟨239, true, (173479/500000)⟩, ⟨235, true, (344101/1000000)⟩, ⟨49, true, (341183/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [101, 98, 29], ⟨145, true, (17533/62500)⟩⟩, ⟨.polynomial 50, [32, 98, 94], ⟨489, true, (327609/1000000)⟩⟩, ⟨.polynomial 51, [31, 97, 66], ⟨156, true, (86713/250000)⟩⟩, ⟨.polynomial 55, [29], ⟨13, true, (120961/1000000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (44967/62500)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (13123/25000)⟩⟩, ⟨.polynomial 57, [34], ⟨135, false, (864859/1000000)⟩⟩, ⟨.polynomial 57, [58], ⟨345, false, (294393/1000000)⟩⟩]
def state29 : List Endpoint := [⟨345, false, (294393/1000000)⟩, ⟨135, false, (864859/1000000)⟩, ⟨145, false, (13123/25000)⟩, ⟨134, false, (44967/62500)⟩, ⟨13, true, (120961/1000000)⟩, ⟨156, true, (86713/250000)⟩, ⟨489, true, (327609/1000000)⟩, ⟨145, true, (17533/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨345, false, (294393/1000000)⟩, ⟨135, false, (864859/1000000)⟩, ⟨145, false, (13123/25000)⟩, ⟨134, false, (44967/62500)⟩, ⟨13, true, (120961/1000000)⟩, ⟨156, true, (86713/250000)⟩, ⟨489, true, (327609/1000000)⟩, ⟨138, true, (334477/1000000)⟩, ⟨359, true, (377741/1000000)⟩, ⟨349, false, (810357/1000000)⟩, ⟨134, true, (11877/25000)⟩, ⟨258, true, (414091/1000000)⟩, ⟨239, true, (173479/500000)⟩, ⟨235, true, (344101/1000000)⟩, ⟨49, true, (341183/1000000)⟩, ⟨45, true, (302963/1000000)⟩, ⟨39, true, (390417/1000000)⟩, ⟨38, true, (312339/1000000)⟩, ⟨24, true, (93483/250000)⟩, ⟨379, true, (143289/1000000)⟩, ⟨79, true, (6561/50000)⟩, ⟨689, true, (58069/250000)⟩, ⟨568, true, (107399/500000)⟩, ⟨168, true, (119699/1000000)⟩, ⟨178, true, (197453/1000000)⟩, ⟨578, true, (56067/500000)⟩, ⟨346, true, (74649/500000)⟩, ⟨47, true, (116963/1000000)⟩, ⟨268, true, (106293/1000000)⟩, ⟨69, true, (12491/62500)⟩, ⟨46, true, (77047/500000)⟩, ⟨279, true, (172159/1000000)⟩, ⟨15, true, (120961/1000000)⟩, ⟨14, true, (37973/250000)⟩, ⟨345, true, (135141/1000000)⟩, ⟨478, true, (141609/1000000)⟩, ⟨148, true, (250713/1000000)⟩, ⟨248, true, (4791/31250)⟩, ⟨356, true, (158101/1000000)⟩, ⟨36, true, (97561/1000000)⟩, ⟨139, true, (37391/100000)⟩, ⟨247, true, (338163/1000000)⟩, ⟨245, true, (357451/1000000)⟩, ⟨56, true, (41809/125000)⟩, ⟨25, true, (194103/500000)⟩, ⟨135, true, (705607/1000000)⟩, ⟨249, true, (709267/1000000)⟩, ⟨35, true, (705607/1000000)⟩, ⟨137, true, (190591/500000)⟩, ⟨37, true, (185371/500000)⟩, ⟨347, true, (184693/1000000)⟩, ⟨27, true, (101103/500000)⟩, ⟨17, true, (53057/500000)⟩, ⟨26, true, (63419/500000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 39, 40, 41, 42, 44, 49, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 84, 30, 53, 17, 86, 80], ⟨368, true, (122563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 83, 91, 52, 48, 14], ⟨357, true, (70741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 30, 90, 55, 17, 44, 78], ⟨456, true, (175477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 31, 91, 56, 36, 88, 39], ⟨146, true, (47193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 32, 92, 57, 31, 45, 39], ⟨467, true, (79313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [71, 33, 93, 58, 19, 51, 11], ⟨469, true, (392549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [72, 34, 94, 59, 26, 37, 75], ⟨679, true, (22617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 45, 50, 46, 96, 47, 79], ⟨169, true, (20047/100000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (20047/100000)⟩, ⟨679, true, (22617/200000)⟩, ⟨469, true, (392549/1000000)⟩, ⟨467, true, (79313/500000)⟩, ⟨146, true, (47193/200000)⟩, ⟨456, true, (175477/1000000)⟩, ⟨357, true, (70741/500000)⟩, ⟨368, true, (122563/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 6, 98, 57, 40, 53], ⟨157, true, (18927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 7, 99, 58, 98, 49, 81], ⟨179, true, (61441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 9, 98, 49, 62, 58, 34], ⟨167, true, (84617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 8, 94, 95, 102, 44, 43], ⟨16, true, (52513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 85, 43, 53, 49, 18], ⟨478, true, (142683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 92, 39, 105, 31, 104], ⟨26, true, (129313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 87, 33, 64, 18, 47, 103], ⟨17, true, (53311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 20, 94, 53, 15, 17], ⟨456, false, (188011/500000)⟩⟩]
def state31 : List Endpoint := [⟨456, false, (188011/500000)⟩, ⟨17, true, (53311/500000)⟩, ⟨26, true, (129313/1000000)⟩, ⟨478, true, (142683/1000000)⟩, ⟨16, true, (52513/500000)⟩, ⟨167, true, (84617/500000)⟩, ⟨179, true, (61441/500000)⟩, ⟨157, true, (18927/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 7, 64, 14, 108, 60, 107], ⟨27, true, (22311/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 9, 95, 96, 62, 25], ⟨356, true, (7933/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 10, 96, 97, 98, 54, 24], ⟨468, true, (150457/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 11, 97, 98, 20, 91], ⟨156, false, (149479/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 11, 94, 97, 50, 63, 8], ⟨67, true, (154523/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 11, 94, 95, 2, 44, 42], ⟨678, true, (30081/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 93, 13, 56, 32, 48], ⟨347, true, (38051/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 92, 93, 48, 70, 40, 39], ⟨37, true, (37873/100000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (37873/100000)⟩, ⟨347, true, (38051/200000)⟩, ⟨678, true, (30081/200000)⟩, ⟨67, true, (154523/1000000)⟩, ⟨156, false, (149479/250000)⟩, ⟨468, true, (150457/1000000)⟩, ⟨356, true, (7933/50000)⟩, ⟨27, true, (22311/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (37873/100000)⟩, ⟨347, true, (38051/200000)⟩, ⟨678, true, (30081/200000)⟩, ⟨67, true, (154523/1000000)⟩, ⟨468, true, (150457/1000000)⟩, ⟨356, true, (7933/50000)⟩, ⟨27, true, (22311/100000)⟩, ⟨456, false, (188011/500000)⟩, ⟨17, true, (53311/500000)⟩, ⟨26, true, (129313/1000000)⟩, ⟨478, true, (142683/1000000)⟩, ⟨16, true, (52513/500000)⟩, ⟨167, true, (84617/500000)⟩, ⟨179, true, (61441/500000)⟩, ⟨157, true, (18927/200000)⟩, ⟨169, true, (20047/100000)⟩, ⟨679, true, (22617/200000)⟩, ⟨469, true, (392549/1000000)⟩, ⟨467, true, (79313/500000)⟩, ⟨146, true, (47193/200000)⟩, ⟨456, true, (175477/1000000)⟩, ⟨357, true, (70741/500000)⟩, ⟨368, true, (122563/1000000)⟩, ⟨345, false, (294393/1000000)⟩, ⟨135, false, (864859/1000000)⟩, ⟨134, false, (44967/62500)⟩, ⟨13, true, (120961/1000000)⟩, ⟨138, true, (334477/1000000)⟩, ⟨258, true, (414091/1000000)⟩, ⟨239, true, (173479/500000)⟩, ⟨379, true, (143289/1000000)⟩, ⟨568, true, (107399/500000)⟩, ⟨168, true, (119699/1000000)⟩, ⟨578, true, (56067/500000)⟩, ⟨268, true, (106293/1000000)⟩, ⟨69, true, (12491/62500)⟩, ⟨15, true, (120961/1000000)⟩, ⟨345, true, (135141/1000000)⟩, ⟨248, true, (4791/31250)⟩, ⟨139, true, (37391/100000)⟩, ⟨135, true, (705607/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 35, 36, 43, 46, 47, 49, 52, 53, 56, 58, 61, 64, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 56, 57, 33, 40, 27, 39], ⟨137, true, (195753/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 57, 58, 34, 6, 23, 66], ⟨367, true, (10597/100000)⟩⟩, ⟨.polynomial 59, [0, 60], ⟨35, true, (35291/50000)⟩⟩, ⟨.polynomial 60, [71, 19], ⟨249, true, (142587/200000)⟩⟩, ⟨.polynomial 61, [2, 62], ⟨135, true, (35291/50000)⟩⟩, ⟨.polynomial 0, [11, 82, 74], ⟨25, true, (40911/100000)⟩⟩, ⟨.polynomial 63, [83, 9, 64], ⟨56, true, (340523/1000000)⟩⟩, ⟨.polynomial 64, [81, 77, 12], ⟨235, true, (17233/50000)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (17233/50000)⟩, ⟨56, true, (340523/1000000)⟩, ⟨25, true, (40911/100000)⟩, ⟨135, true, (35291/50000)⟩, ⟨249, true, (142587/200000)⟩, ⟨35, true, (35291/50000)⟩, ⟨367, true, (10597/100000)⟩, ⟨137, true, (195753/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 92, [82, 76, 6], ⟨237, true, (29197/100000)⟩⟩, ⟨.polynomial 65, [80, 79, 29], ⟨245, true, (361477/1000000)⟩⟩, ⟨.polynomial 66, [81, 78, 28], ⟨247, true, (172313/500000)⟩⟩, ⟨.polynomial 100, [60, 0, 71], ⟨279, false, (21937/50000)⟩⟩, ⟨.polynomial 67, [80, 46, 14], ⟨278, true, (174849/500000)⟩⟩, ⟨.polynomial 68, [34, 43, 70], ⟨359, true, (377771/1000000)⟩⟩, ⟨.polynomial 69, [80, 36, 46], ⟨138, true, (167631/500000)⟩⟩, ⟨.polynomial 70, [81, 80, 30], ⟨139, true, (38647/100000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (38647/100000)⟩, ⟨138, true, (167631/500000)⟩, ⟨359, true, (377771/1000000)⟩, ⟨278, true, (174849/500000)⟩, ⟨279, false, (21937/50000)⟩, ⟨247, true, (172313/500000)⟩, ⟨245, true, (361477/1000000)⟩, ⟨237, true, (29197/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 93, [80, 77, 30], ⟨145, true, (56127/200000)⟩⟩, ⟨.polynomial 71, [78, 77, 30], ⟨149, true, (154441/500000)⟩⟩, ⟨.polynomial 72, [28, 78, 74], ⟨489, true, (328683/1000000)⟩⟩, ⟨.polynomial 73, [77, 76, 35], ⟨569, true, (59817/200000)⟩⟩, ⟨.polynomial 5, [93, 16, 49, 58, 67], ⟨234, true, (136353/1000000)⟩⟩, ⟨.polynomial 74, [18, 87, 47, 26, 45], ⟨36, true, (12261/125000)⟩⟩, ⟨.polynomial 75, [59, 7, 89, 17, 47], ⟨358, true, (4819/31250)⟩⟩, ⟨.polynomial 9, [18, 88, 9, 89, 68], ⟨356, true, (19837/125000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (19837/125000)⟩, ⟨358, true, (4819/31250)⟩, ⟨36, true, (12261/125000)⟩, ⟨234, true, (136353/1000000)⟩, ⟨569, true, (59817/200000)⟩, ⟨489, true, (328683/1000000)⟩, ⟨149, true, (154441/500000)⟩, ⟨145, true, (56127/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 76, [3, 87, 14, 91, 47], ⟨248, true, (78633/500000)⟩⟩, ⟨.polynomial 11, [97, 6, 0, 7, 74], ⟨148, true, (31837/125000)⟩⟩, ⟨.polynomial 12, [23, 95, 103, 18, 80], ⟨357, true, (70793/500000)⟩⟩, ⟨.polynomial 77, [63, 0, 104, 22, 79], ⟨157, true, (5917/62500)⟩⟩, ⟨.polynomial 78, [23, 91, 5, 11, 71], ⟨345, true, (27213/200000)⟩⟩, ⟨.polynomial 14, [107, 11, 105, 101, 77], ⟨14, true, (19019/125000)⟩⟩, ⟨.polynomial 15, [56, 89, 106, 25, 75], ⟨15, true, (24217/200000)⟩⟩, ⟨.polynomial 79, [102, 11, 101, 48, 38], ⟨269, true, (171059/1000000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (171059/1000000)⟩, ⟨15, true, (24217/200000)⟩, ⟨14, true, (19019/125000)⟩, ⟨345, true, (27213/200000)⟩, ⟨157, true, (5917/62500)⟩, ⟨357, true, (70793/500000)⟩, ⟨148, true, (31837/125000)⟩, ⟨248, true, (78633/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 95, [23, 92, 21, 62, 78], ⟨279, true, (176961/1000000)⟩⟩, ⟨.polynomial 16, [22, 89, 20, 93, 21], ⟨478, true, (18397/125000)⟩⟩, ⟨.polynomial 21, [9, 69, 15, 43, 30, 109, 81], ⟨46, true, (8001/50000)⟩⟩, ⟨.polynomial 80, [94, 13, 19, 28, 21, 46, 59], ⟨69, true, (52147/250000)⟩⟩, ⟨.polynomial 81, [99, 110, 13, 107, 103, 106, 59], ⟨268, true, (107473/1000000)⟩⟩, ⟨.polynomial 26, [7, 10, 98, 34, 45, 8, 61], ⟨47, true, (117581/1000000)⟩⟩, ⟨.polynomial 96, [13, 103, 19, 112, 34, 60, 85], ⟨346, true, (6051/40000)⟩⟩, ⟨.polynomial 97, [108, 20, 26, 101, 67, 99, 88], ⟨578, true, (115933/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (115933/1000000)⟩, ⟨346, true, (6051/40000)⟩, ⟨47, true, (117581/1000000)⟩, ⟨268, true, (107473/1000000)⟩, ⟨69, true, (52147/250000)⟩, ⟨46, true, (8001/50000)⟩, ⟨478, true, (18397/125000)⟩, ⟨279, true, (176961/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨578, true, (115933/1000000)⟩, ⟨346, true, (6051/40000)⟩, ⟨47, true, (117581/1000000)⟩, ⟨268, true, (107473/1000000)⟩, ⟨69, true, (52147/250000)⟩, ⟨46, true, (8001/50000)⟩, ⟨478, true, (18397/125000)⟩, ⟨279, true, (176961/1000000)⟩, ⟨269, true, (171059/1000000)⟩, ⟨15, true, (24217/200000)⟩, ⟨14, true, (19019/125000)⟩, ⟨345, true, (27213/200000)⟩, ⟨157, true, (5917/62500)⟩, ⟨357, true, (70793/500000)⟩, ⟨148, true, (31837/125000)⟩, ⟨248, true, (78633/500000)⟩, ⟨356, true, (19837/125000)⟩, ⟨358, true, (4819/31250)⟩, ⟨36, true, (12261/125000)⟩, ⟨145, true, (56127/200000)⟩, ⟨139, true, (38647/100000)⟩, ⟨138, true, (167631/500000)⟩, ⟨247, true, (172313/500000)⟩, ⟨245, true, (361477/1000000)⟩, ⟨56, true, (340523/1000000)⟩, ⟨25, true, (40911/100000)⟩, ⟨135, true, (35291/50000)⟩, ⟨249, true, (142587/200000)⟩, ⟨35, true, (35291/50000)⟩, ⟨137, true, (195753/500000)⟩, ⟨37, true, (37873/100000)⟩, ⟨347, true, (38051/200000)⟩, ⟨468, true, (150457/1000000)⟩, ⟨27, true, (22311/100000)⟩, ⟨17, true, (53311/500000)⟩, ⟨26, true, (129313/1000000)⟩, ⟨167, true, (84617/500000)⟩, ⟨179, true, (61441/500000)⟩, ⟨169, true, (20047/100000)⟩, ⟨469, true, (392549/1000000)⟩, ⟨146, true, (47193/200000)⟩, ⟨368, true, (122563/1000000)⟩, ⟨345, false, (294393/1000000)⟩, ⟨135, false, (864859/1000000)⟩, ⟨134, false, (44967/62500)⟩, ⟨13, true, (120961/1000000)⟩, ⟨379, true, (143289/1000000)⟩, ⟨568, true, (107399/500000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 44, 46, 48, 49, 52, 53, 55, 57, 59, 62, 63, 64, 65, 66, 70, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 98, [70, 29, 17, 68, 74, 12, 42], ⟨178, true, (2023/10000)⟩⟩, ⟨.polynomial 82, [27, 83, 10, 42, 46, 48, 60], ⟨168, true, (7611/62500)⟩⟩, ⟨.polynomial 83, [13, 0, 21, 43, 28, 34, 46], ⟨568, true, (109219/500000)⟩⟩, ⟨.polynomial 84, [17, 75, 24, 42, 77, 41, 47], ⟨689, true, (60439/250000)⟩⟩, ⟨.polynomial 36, [32, 41, 13, 50, 49, 68, 47], ⟨79, true, (133353/1000000)⟩⟩, ⟨.polynomial 37, [31, 68, 26, 69, 22, 42, 55], ⟨379, true, (72313/500000)⟩⟩, ⟨.polynomial 85, [41, 11, 84], ⟨24, true, (382333/1000000)⟩⟩, ⟨.polynomial 87, [25, 89, 48], ⟨38, true, (313651/1000000)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (313651/1000000)⟩, ⟨24, true, (382333/1000000)⟩, ⟨379, true, (72313/500000)⟩, ⟨79, true, (133353/1000000)⟩, ⟨689, true, (60439/250000)⟩, ⟨568, true, (109219/500000)⟩, ⟨168, true, (7611/62500)⟩, ⟨178, true, (2023/10000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [26, 12, 80], ⟨39, true, (99919/250000)⟩⟩, ⟨.polynomial 40, [11, 93, 80], ⟨45, true, (303581/1000000)⟩⟩, ⟨.polynomial 41, [12, 5, 77], ⟨49, true, (171967/500000)⟩⟩, ⟨.polynomial 43, [92, 88, 27], ⟨235, true, (43087/125000)⟩⟩, ⟨.polynomial 88, [93, 20, 84], ⟨239, true, (357059/1000000)⟩⟩, ⟨.polynomial 89, [90, 16, 10], ⟨258, true, (418911/1000000)⟩⟩, ⟨.polynomial 90, [15, 87, 54], ⟨134, true, (6003/12500)⟩⟩, ⟨.polynomial 99, [59, 35, 66], ⟨349, false, (159411/200000)⟩⟩]
def state39 : List Endpoint := [⟨349, false, (159411/200000)⟩, ⟨134, true, (6003/12500)⟩, ⟨258, true, (418911/1000000)⟩, ⟨239, true, (357059/1000000)⟩, ⟨235, true, (43087/125000)⟩, ⟨49, true, (171967/500000)⟩, ⟨45, true, (303581/1000000)⟩, ⟨39, true, (99919/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [29, 10, 80], ⟨359, true, (94803/250000)⟩⟩, ⟨.polynomial 48, [90, 58, 15], ⟨138, true, (337339/1000000)⟩⟩, ⟨.polynomial 91, [89, 86, 30], ⟨145, true, (8771/31250)⟩⟩, ⟨.polynomial 50, [25, 86, 82], ⟨489, true, (41647/125000)⟩⟩, ⟨.polynomial 51, [32, 85, 56], ⟨156, true, (178453/500000)⟩⟩, ⟨.polynomial 55, [30], ⟨13, true, (24217/200000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (22479/31250)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (6497/12500)⟩⟩]
def state40 : List Endpoint := [⟨145, false, (6497/12500)⟩, ⟨134, false, (22479/31250)⟩, ⟨13, true, (24217/200000)⟩, ⟨156, true, (178453/500000)⟩, ⟨489, true, (41647/125000)⟩, ⟨145, true, (8771/31250)⟩, ⟨138, true, (337339/1000000)⟩, ⟨359, true, (94803/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [35], ⟨135, false, (172787/200000)⟩⟩, ⟨.polynomial 57, [51], ⟨345, false, (14709/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 104, 31, 61, 18, 106, 100], ⟨368, true, (122739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 103, 111, 60, 55, 15], ⟨357, true, (141591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 31, 110, 63, 18, 51, 98], ⟨456, true, (176687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 32, 111, 64, 39, 108, 43], ⟨146, true, (237459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 33, 112, 65, 32, 52, 36], ⟨467, true, (20179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 34, 113, 66, 20, 58, 11], ⟨469, true, (198651/500000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (198651/500000)⟩, ⟨467, true, (20179/125000)⟩, ⟨146, true, (237459/1000000)⟩, ⟨456, true, (176687/1000000)⟩, ⟨357, true, (141591/1000000)⟩, ⟨368, true, (122739/1000000)⟩, ⟨345, false, (14709/50000)⟩, ⟨135, false, (172787/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [92, 35, 114, 67, 27, 39, 95], ⟨679, true, (114353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 49, 57, 51, 116, 53, 99], ⟨169, true, (103653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [93, 6, 118, 64, 43, 60], ⟨157, true, (94693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 7, 119, 65, 118, 55, 101], ⟨179, true, (62109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [94, 9, 118, 54, 70, 65, 35], ⟨167, true, (172279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [94, 8, 114, 115, 122, 47, 46], ⟨16, true, (2627/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [94, 105, 45, 60, 53, 18], ⟨478, true, (36927/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 112, 40, 125, 32, 124], ⟨26, true, (130407/1000000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (130407/1000000)⟩, ⟨478, true, (36927/250000)⟩, ⟨16, true, (2627/25000)⟩, ⟨167, true, (172279/1000000)⟩, ⟨179, true, (62109/500000)⟩, ⟨157, true, (94693/1000000)⟩, ⟨169, true, (103653/500000)⟩, ⟨679, true, (114353/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨26, true, (130407/1000000)⟩, ⟨478, true, (36927/250000)⟩, ⟨16, true, (2627/25000)⟩, ⟨167, true, (172279/1000000)⟩, ⟨179, true, (62109/500000)⟩, ⟨157, true, (94693/1000000)⟩, ⟨169, true, (103653/500000)⟩, ⟨679, true, (114353/1000000)⟩, ⟨469, true, (198651/500000)⟩, ⟨467, true, (20179/125000)⟩, ⟨146, true, (237459/1000000)⟩, ⟨456, true, (176687/1000000)⟩, ⟨357, true, (141591/1000000)⟩, ⟨368, true, (122739/1000000)⟩, ⟨345, false, (14709/50000)⟩, ⟨135, false, (172787/200000)⟩, ⟨145, false, (6497/12500)⟩, ⟨134, false, (22479/31250)⟩, ⟨13, true, (24217/200000)⟩, ⟨156, true, (178453/500000)⟩, ⟨489, true, (41647/125000)⟩, ⟨138, true, (337339/1000000)⟩, ⟨359, true, (94803/250000)⟩, ⟨349, false, (159411/200000)⟩, ⟨134, true, (6003/12500)⟩, ⟨258, true, (418911/1000000)⟩, ⟨239, true, (357059/1000000)⟩, ⟨39, true, (99919/250000)⟩, ⟨38, true, (313651/1000000)⟩, ⟨379, true, (72313/500000)⟩, ⟨689, true, (60439/250000)⟩, ⟨568, true, (109219/500000)⟩, ⟨168, true, (7611/62500)⟩, ⟨178, true, (2023/10000)⟩, ⟨578, true, (115933/1000000)⟩, ⟨346, true, (6051/40000)⟩, ⟨268, true, (107473/1000000)⟩, ⟨69, true, (52147/250000)⟩, ⟨15, true, (24217/200000)⟩, ⟨14, true, (19019/125000)⟩, ⟨345, true, (27213/200000)⟩, ⟨148, true, (31837/125000)⟩, ⟨248, true, (78633/500000)⟩, ⟨356, true, (19837/125000)⟩, ⟨139, true, (38647/100000)⟩, ⟨56, true, (340523/1000000)⟩, ⟨25, true, (40911/100000)⟩, ⟨135, true, (35291/50000)⟩, ⟨35, true, (35291/50000)⟩, ⟨137, true, (195753/500000)⟩, ⟨347, true, (38051/200000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43, 44, 49, 50, 51, 54, 55, 56, 60, 64, 65, 66, 68, 69, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 70, 29, 50, 18, 39, 86], ⟨17, true, (10701/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 20, 77, 44, 15, 17], ⟨456, false, (370619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 7, 51, 14, 91, 48, 90], ⟨27, true, (189/800)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 9, 78, 79, 50, 25], ⟨356, true, (158907/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [59, 10, 79, 80, 81, 45, 24], ⟨468, true, (30371/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [60, 11, 80, 81, 20, 74], ⟨156, false, (298631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 10, 76, 77, 1, 38, 36], ⟨678, true, (9617/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 10, 75, 12, 47, 31, 42], ⟨347, true, (48017/250000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (48017/250000)⟩, ⟨678, true, (9617/62500)⟩, ⟨156, false, (298631/500000)⟩, ⟨468, true, (30371/200000)⟩, ⟨356, true, (158907/1000000)⟩, ⟨27, true, (189/800)⟩, ⟨456, false, (370619/1000000)⟩, ⟨17, true, (10701/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 41, 42, 13, 53, 10, 93], ⟨67, true, (19663/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [61, 75, 76, 43, 57, 37, 36], ⟨37, true, (381677/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 76, 77, 44, 57, 31, 54], ⟨137, true, (395873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 77, 78, 45, 7, 24, 86], ⟨367, true, (26507/250000)⟩⟩, ⟨.polynomial 59, [0, 80], ⟨35, true, (352939/500000)⟩⟩, ⟨.polynomial 60, [91, 20], ⟨249, true, (714203/1000000)⟩⟩, ⟨.polynomial 61, [2, 82], ⟨135, true, (352939/500000)⟩⟩, ⟨.polynomial 63, [102, 6, 83], ⟨56, true, (42913/125000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (42913/125000)⟩, ⟨135, true, (352939/500000)⟩, ⟨249, true, (714203/1000000)⟩, ⟨35, true, (352939/500000)⟩, ⟨367, true, (26507/250000)⟩, ⟨137, true, (395873/1000000)⟩, ⟨37, true, (381677/1000000)⟩, ⟨67, true, (19663/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [100, 96, 12], ⟨235, true, (344907/1000000)⟩⟩, ⟨.polynomial 92, [101, 95, 5], ⟨237, true, (73007/250000)⟩⟩, ⟨.polynomial 65, [99, 98, 29], ⟨245, true, (362687/1000000)⟩⟩, ⟨.polynomial 66, [100, 97, 28], ⟨247, true, (43429/125000)⟩⟩, ⟨.polynomial 100, [79, 0, 90], ⟨279, false, (217967/500000)⟩⟩, ⟨.polynomial 67, [99, 57, 14], ⟨278, true, (70869/200000)⟩⟩, ⟨.polynomial 2, [14, 51, 92], ⟨349, true, (214847/500000)⟩⟩, ⟨.polynomial 68, [35, 52, 90], ⟨359, true, (379217/1000000)⟩⟩]
def state45 : List Endpoint := [⟨359, true, (379217/1000000)⟩, ⟨349, true, (214847/500000)⟩, ⟨278, true, (70869/200000)⟩, ⟨279, false, (217967/500000)⟩, ⟨247, true, (43429/125000)⟩, ⟨245, true, (362687/1000000)⟩, ⟨237, true, (73007/250000)⟩, ⟨235, true, (344907/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [100, 37, 56], ⟨138, true, (67503/200000)⟩⟩, ⟨.polynomial 70, [101, 100, 31], ⟨139, true, (196653/500000)⟩⟩, ⟨.polynomial 93, [100, 97, 31], ⟨145, true, (280693/1000000)⟩⟩, ⟨.polynomial 71, [98, 97, 31], ⟨149, true, (155109/500000)⟩⟩, ⟨.polynomial 72, [29, 98, 94], ⟨489, true, (83427/250000)⟩⟩, ⟨.polynomial 73, [97, 96, 36], ⟨569, true, (300353/1000000)⟩⟩, ⟨.polynomial 5, [113, 16, 56, 72, 87], ⟨234, true, (69933/500000)⟩⟩, ⟨.polynomial 74, [18, 107, 49, 27, 46], ⟨36, true, (98257/1000000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (98257/1000000)⟩, ⟨234, true, (69933/500000)⟩, ⟨569, true, (300353/1000000)⟩, ⟨489, true, (83427/250000)⟩, ⟨149, true, (155109/500000)⟩, ⟨145, true, (280693/1000000)⟩, ⟨139, true, (196653/500000)⟩, ⟨138, true, (67503/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨36, true, (98257/1000000)⟩, ⟨234, true, (69933/500000)⟩, ⟨569, true, (300353/1000000)⟩, ⟨489, true, (83427/250000)⟩, ⟨149, true, (155109/500000)⟩, ⟨145, true, (280693/1000000)⟩, ⟨139, true, (196653/500000)⟩, ⟨138, true, (67503/200000)⟩, ⟨359, true, (379217/1000000)⟩, ⟨349, true, (214847/500000)⟩, ⟨278, true, (70869/200000)⟩, ⟨279, false, (217967/500000)⟩, ⟨247, true, (43429/125000)⟩, ⟨245, true, (362687/1000000)⟩, ⟨237, true, (73007/250000)⟩, ⟨235, true, (344907/1000000)⟩, ⟨56, true, (42913/125000)⟩, ⟨135, true, (352939/500000)⟩, ⟨249, true, (714203/1000000)⟩, ⟨35, true, (352939/500000)⟩, ⟨137, true, (395873/1000000)⟩, ⟨37, true, (381677/1000000)⟩, ⟨347, true, (48017/250000)⟩, ⟨468, true, (30371/200000)⟩, ⟨27, true, (189/800)⟩, ⟨456, false, (370619/1000000)⟩, ⟨17, true, (10701/100000)⟩, ⟨26, true, (130407/1000000)⟩, ⟨16, true, (2627/25000)⟩, ⟨167, true, (172279/1000000)⟩, ⟨179, true, (62109/500000)⟩, ⟨169, true, (103653/500000)⟩, ⟨469, true, (198651/500000)⟩, ⟨146, true, (237459/1000000)⟩, ⟨368, true, (122739/1000000)⟩, ⟨345, false, (14709/50000)⟩, ⟨135, false, (172787/200000)⟩, ⟨134, false, (22479/31250)⟩, ⟨13, true, (24217/200000)⟩, ⟨349, false, (159411/200000)⟩, ⟨258, true, (418911/1000000)⟩, ⟨379, true, (72313/500000)⟩, ⟨568, true, (109219/500000)⟩, ⟨69, true, (52147/250000)⟩, ⟨15, true, (24217/200000)⟩, ⟨345, true, (27213/200000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 29, 30, 31, 32, 34, 35, 36, 38, 40, 42, 45, 46, 47, 49, 50, 55, 57, 61, 63, 69, 70, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [45, 7, 72, 17, 37], ⟨358, true, (155103/1000000)⟩⟩, ⟨.polynomial 101, [73, 7, 10, 8, 38], ⟨389, true, (50493/200000)⟩⟩, ⟨.polynomial 9, [19, 72, 10, 73, 52], ⟨356, true, (39729/250000)⟩⟩, ⟨.polynomial 76, [4, 71, 16, 75, 38], ⟨248, true, (158873/1000000)⟩⟩, ⟨.polynomial 11, [81, 7, 0, 8, 58], ⟨148, true, (258551/1000000)⟩⟩, ⟨.polynomial 12, [24, 79, 87, 20, 64], ⟨357, true, (141627/1000000)⟩⟩, ⟨.polynomial 77, [50, 0, 88, 23, 63], ⟨157, true, (5919/62500)⟩⟩, ⟨.polynomial 78, [24, 75, 6, 12, 55], ⟨345, true, (136397/1000000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (136397/1000000)⟩, ⟨157, true, (5919/62500)⟩, ⟨357, true, (141627/1000000)⟩, ⟨148, true, (258551/1000000)⟩, ⟨248, true, (158873/1000000)⟩, ⟨356, true, (39729/250000)⟩, ⟨389, true, (50493/200000)⟩, ⟨358, true, (155103/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 14, [91, 12, 89, 85, 61], ⟨14, true, (76197/500000)⟩⟩, ⟨.polynomial 15, [47, 73, 90, 26, 59], ⟨15, true, (121111/1000000)⟩⟩, ⟨.polynomial 79, [86, 12, 85, 42, 35], ⟨269, true, (175063/1000000)⟩⟩, ⟨.polynomial 95, [25, 76, 23, 52, 62], ⟨279, true, (178977/1000000)⟩⟩, ⟨.polynomial 16, [24, 73, 22, 77, 23], ⟨478, true, (149713/1000000)⟩⟩, ⟨.polynomial 21, [9, 56, 16, 40, 31, 93, 65], ⟨46, true, (81631/500000)⟩⟩, ⟨.polynomial 80, [78, 14, 20, 30, 22, 42, 50], ⟨69, true, (21299/100000)⟩⟩, ⟨.polynomial 81, [83, 94, 14, 91, 87, 90, 50], ⟨268, true, (107833/1000000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (107833/1000000)⟩, ⟨69, true, (21299/100000)⟩, ⟨46, true, (81631/500000)⟩, ⟨478, true, (149713/1000000)⟩, ⟨279, true, (178977/1000000)⟩, ⟨269, true, (175063/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨14, true, (76197/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 26, [7, 10, 82, 35, 42, 8, 52], ⟨47, true, (58931/500000)⟩⟩, ⟨.polynomial 28, [12, 87, 20, 88, 21, 51, 63], ⟨346, true, (152517/1000000)⟩⟩, ⟨.polynomial 97, [92, 21, 28, 85, 58, 83, 72], ⟨578, true, (117471/1000000)⟩⟩, ⟨.polynomial 102, [91, 49, 22, 39, 17, 85, 58], ⟨178, true, (209693/1000000)⟩⟩, ⟨.polynomial 82, [37, 100, 10, 54, 58, 62, 77], ⟨168, true, (24469/200000)⟩⟩, ⟨.polynomial 83, [13, 0, 26, 55, 38, 44, 58], ⟨568, true, (220109/1000000)⟩⟩, ⟨.polynomial 84, [17, 92, 29, 54, 94, 53, 59], ⟨689, true, (123323/500000)⟩⟩, ⟨.polynomial 36, [42, 53, 13, 64, 61, 85, 59], ⟨79, true, (134801/1000000)⟩⟩]
def state49 : List Endpoint := [⟨79, true, (134801/1000000)⟩, ⟨689, true, (123323/500000)⟩, ⟨568, true, (220109/1000000)⟩, ⟨168, true, (24469/200000)⟩, ⟨178, true, (209693/1000000)⟩, ⟨578, true, (117471/1000000)⟩, ⟨346, true, (152517/1000000)⟩, ⟨47, true, (58931/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [41, 85, 31, 86, 23, 54, 72], ⟨379, true, (145291/1000000)⟩⟩, ⟨.polynomial 85, [52, 11, 101], ⟨24, true, (386669/1000000)⟩⟩, ⟨.polynomial 87, [26, 106, 60], ⟨38, true, (78499/250000)⟩⟩, ⟨.polynomial 39, [27, 12, 97], ⟨39, true, (404247/1000000)⟩⟩, ⟨.polynomial 40, [11, 110, 97], ⟨45, true, (151931/500000)⟩⟩, ⟨.polynomial 41, [12, 5, 94], ⟨49, true, (345663/1000000)⟩⟩, ⟨.polynomial 43, [109, 105, 27], ⟨235, true, (86229/250000)⟩⟩, ⟨.polynomial 88, [110, 20, 101], ⟨239, true, (361063/1000000)⟩⟩]
def state50 : List Endpoint := [⟨239, true, (361063/1000000)⟩, ⟨235, true, (86229/250000)⟩, ⟨49, true, (345663/1000000)⟩, ⟨45, true, (151931/500000)⟩, ⟨39, true, (404247/1000000)⟩, ⟨38, true, (78499/250000)⟩, ⟨24, true, (386669/1000000)⟩, ⟨379, true, (145291/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 89, [107, 16, 10], ⟨258, true, (210471/500000)⟩⟩, ⟨.polynomial 90, [15, 104, 66], ⟨134, true, (15093/31250)⟩⟩, ⟨.polynomial 99, [71, 40, 83], ⟨349, false, (31603/40000)⟩⟩, ⟨.polynomial 46, [29, 10, 97], ⟨359, true, (189959/500000)⟩⟩, ⟨.polynomial 48, [107, 70, 15], ⟨138, true, (84521/250000)⟩⟩, ⟨.polynomial 91, [106, 103, 30], ⟨145, true, (4386/15625)⟩⟩, ⟨.polynomial 50, [25, 103, 99], ⟨489, true, (335713/1000000)⟩⟩, ⟨.polynomial 51, [32, 102, 68], ⟨156, true, (359983/1000000)⟩⟩]
def state51 : List Endpoint := [⟨156, true, (359983/1000000)⟩, ⟨489, true, (335713/1000000)⟩, ⟨145, true, (4386/15625)⟩, ⟨138, true, (84521/250000)⟩, ⟨359, true, (189959/500000)⟩, ⟨349, false, (31603/40000)⟩, ⟨134, true, (15093/31250)⟩, ⟨258, true, (210471/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨156, true, (359983/1000000)⟩, ⟨489, true, (335713/1000000)⟩, ⟨145, true, (4386/15625)⟩, ⟨138, true, (84521/250000)⟩, ⟨359, true, (189959/500000)⟩, ⟨349, false, (31603/40000)⟩, ⟨134, true, (15093/31250)⟩, ⟨258, true, (210471/500000)⟩, ⟨239, true, (361063/1000000)⟩, ⟨235, true, (86229/250000)⟩, ⟨49, true, (345663/1000000)⟩, ⟨45, true, (151931/500000)⟩, ⟨39, true, (404247/1000000)⟩, ⟨38, true, (78499/250000)⟩, ⟨24, true, (386669/1000000)⟩, ⟨379, true, (145291/1000000)⟩, ⟨79, true, (134801/1000000)⟩, ⟨689, true, (123323/500000)⟩, ⟨568, true, (220109/1000000)⟩, ⟨168, true, (24469/200000)⟩, ⟨178, true, (209693/1000000)⟩, ⟨578, true, (117471/1000000)⟩, ⟨346, true, (152517/1000000)⟩, ⟨47, true, (58931/500000)⟩, ⟨268, true, (107833/1000000)⟩, ⟨69, true, (21299/100000)⟩, ⟨46, true, (81631/500000)⟩, ⟨478, true, (149713/1000000)⟩, ⟨279, true, (178977/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨14, true, (76197/500000)⟩, ⟨345, true, (136397/1000000)⟩, ⟨148, true, (258551/1000000)⟩, ⟨248, true, (158873/1000000)⟩, ⟨356, true, (39729/250000)⟩, ⟨36, true, (98257/1000000)⟩, ⟨139, true, (196653/500000)⟩, ⟨247, true, (43429/125000)⟩, ⟨245, true, (362687/1000000)⟩, ⟨56, true, (42913/125000)⟩, ⟨135, true, (352939/500000)⟩, ⟨249, true, (714203/1000000)⟩, ⟨35, true, (352939/500000)⟩, ⟨137, true, (395873/1000000)⟩, ⟨37, true, (381677/1000000)⟩, ⟨347, true, (48017/250000)⟩, ⟨27, true, (189/800)⟩, ⟨17, true, (10701/100000)⟩, ⟨26, true, (130407/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 36, 37, 40, 46, 52, 53, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [29], ⟨13, true, (121111/1000000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (11239/15625)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (16157/31250)⟩⟩, ⟨.polynomial 57, [34], ⟨135, false, (863603/1000000)⟩⟩, ⟨.polynomial 57, [44], ⟨345, false, (147061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 84, 31, 53, 18, 86, 80], ⟨368, true, (61393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 83, 91, 52, 48, 15], ⟨357, true, (35407/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 31, 90, 55, 18, 45, 78], ⟨456, true, (11067/62500)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (11067/62500)⟩, ⟨357, true, (35407/250000)⟩, ⟨368, true, (61393/500000)⟩, ⟨345, false, (147061/500000)⟩, ⟨135, false, (863603/1000000)⟩, ⟨145, false, (16157/31250)⟩, ⟨134, false, (11239/15625)⟩, ⟨13, true, (121111/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 32, 91, 56, 38, 88, 40], ⟨146, true, (238687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 33, 92, 57, 32, 46, 36], ⟨467, true, (162701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [71, 34, 93, 58, 20, 51, 11], ⟨469, true, (79897/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [72, 35, 94, 59, 27, 39, 75], ⟨679, true, (57491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 46, 51, 47, 96, 48, 79], ⟨169, true, (52731/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 6, 98, 57, 42, 53], ⟨157, true, (23677/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 7, 99, 58, 98, 50, 81], ⟨179, true, (24989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 9, 98, 50, 62, 58, 35], ⟨167, true, (87317/500000)⟩⟩]
def state53 : List Endpoint := [⟨167, true, (87317/500000)⟩, ⟨179, true, (24989/200000)⟩, ⟨157, true, (23677/250000)⟩, ⟨169, true, (52731/250000)⟩, ⟨679, true, (57491/500000)⟩, ⟨469, true, (79897/200000)⟩, ⟨467, true, (162701/1000000)⟩, ⟨146, true, (238687/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 8, 94, 95, 102, 46, 45], ⟨16, true, (105117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 85, 45, 54, 50, 18], ⟨478, true, (149951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 92, 40, 105, 32, 104], ⟨26, true, (130969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [24, 87, 34, 64, 18, 49, 103], ⟨17, true, (107231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 20, 94, 54, 15, 17], ⟨456, false, (368433/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [74, 8, 94, 95, 61, 25], ⟨356, true, (79509/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [75, 9, 95, 96, 97, 54, 23], ⟨468, true, (152791/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [76, 10, 96, 97, 19, 90], ⟨156, false, (597027/1000000)⟩⟩]
def state54 : List Endpoint := [⟨156, false, (597027/1000000)⟩, ⟨468, true, (152791/1000000)⟩, ⟨356, true, (79509/500000)⟩, ⟨456, false, (368433/1000000)⟩, ⟨17, true, (107231/1000000)⟩, ⟨26, true, (130969/1000000)⟩, ⟨478, true, (149951/1000000)⟩, ⟨16, true, (105117/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 9, 92, 93, 1, 43, 41], ⟨678, true, (155453/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 91, 11, 56, 31, 47], ⟨347, true, (192941/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [77, 46, 47, 12, 65, 9, 109], ⟨67, true, (160347/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [77, 91, 92, 48, 69, 40, 39], ⟨37, true, (382903/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 92, 93, 49, 68, 31, 64], ⟨137, true, (397683/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [79, 93, 94, 50, 7, 23, 102], ⟨367, true, (106049/1000000)⟩⟩, ⟨.polynomial 59, [0, 96], ⟨35, true, (705899/1000000)⟩⟩, ⟨.polynomial 60, [107, 19], ⟨249, true, (44677/62500)⟩⟩]
def state55 : List Endpoint := [⟨249, true, (44677/62500)⟩, ⟨35, true, (705899/1000000)⟩, ⟨367, true, (106049/1000000)⟩, ⟨137, true, (397683/1000000)⟩, ⟨37, true, (382903/1000000)⟩, ⟨67, true, (160347/1000000)⟩, ⟨347, true, (192941/1000000)⟩, ⟨678, true, (155453/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨249, true, (44677/62500)⟩, ⟨35, true, (705899/1000000)⟩, ⟨367, true, (106049/1000000)⟩, ⟨137, true, (397683/1000000)⟩, ⟨37, true, (382903/1000000)⟩, ⟨67, true, (160347/1000000)⟩, ⟨347, true, (192941/1000000)⟩, ⟨678, true, (155453/1000000)⟩, ⟨468, true, (152791/1000000)⟩, ⟨356, true, (79509/500000)⟩, ⟨456, false, (368433/1000000)⟩, ⟨17, true, (107231/1000000)⟩, ⟨26, true, (130969/1000000)⟩, ⟨478, true, (149951/1000000)⟩, ⟨16, true, (105117/1000000)⟩, ⟨167, true, (87317/500000)⟩, ⟨179, true, (24989/200000)⟩, ⟨157, true, (23677/250000)⟩, ⟨169, true, (52731/250000)⟩, ⟨679, true, (57491/500000)⟩, ⟨469, true, (79897/200000)⟩, ⟨467, true, (162701/1000000)⟩, ⟨146, true, (238687/1000000)⟩, ⟨456, true, (11067/62500)⟩, ⟨357, true, (35407/250000)⟩, ⟨368, true, (61393/500000)⟩, ⟨345, false, (147061/500000)⟩, ⟨135, false, (863603/1000000)⟩, ⟨134, false, (11239/15625)⟩, ⟨13, true, (121111/1000000)⟩, ⟨349, false, (31603/40000)⟩, ⟨258, true, (210471/500000)⟩, ⟨239, true, (361063/1000000)⟩, ⟨379, true, (145291/1000000)⟩, ⟨568, true, (220109/1000000)⟩, ⟨168, true, (24469/200000)⟩, ⟨268, true, (107833/1000000)⟩, ⟨69, true, (21299/100000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨345, true, (136397/1000000)⟩, ⟨248, true, (158873/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 37, 39, 40, 47, 50, 51, 56, 57, 61, 63, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 61, [2, 58], ⟨135, true, (705899/1000000)⟩⟩, ⟨.polynomial 63, [78, 6, 59], ⟨56, true, (346347/1000000)⟩⟩, ⟨.polynomial 64, [76, 72, 11], ⟨235, true, (172509/500000)⟩⟩, ⟨.polynomial 92, [77, 71, 5], ⟨237, true, (292049/1000000)⟩⟩, ⟨.polynomial 65, [75, 74, 27], ⟨245, true, (5673/15625)⟩⟩, ⟨.polynomial 66, [76, 73, 26], ⟨247, true, (348701/1000000)⟩⟩, ⟨.polynomial 100, [55, 0, 66], ⟨279, false, (86933/200000)⟩⟩, ⟨.polynomial 67, [75, 43, 14], ⟨278, true, (178143/500000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (178143/500000)⟩, ⟨279, false, (86933/200000)⟩, ⟨247, true, (348701/1000000)⟩, ⟨245, true, (5673/15625)⟩, ⟨237, true, (292049/1000000)⟩, ⟨235, true, (172509/500000)⟩, ⟨56, true, (346347/1000000)⟩, ⟨135, true, (705899/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 2, [14, 41, 68], ⟨349, true, (6738/15625)⟩⟩, ⟨.polynomial 68, [33, 42, 66], ⟨359, true, (379919/1000000)⟩⟩, ⟨.polynomial 69, [76, 35, 45], ⟨138, true, (338131/1000000)⟩⟩, ⟨.polynomial 70, [77, 76, 29], ⟨139, true, (99231/250000)⟩⟩, ⟨.polynomial 93, [76, 73, 29], ⟨145, true, (70177/250000)⟩⟩, ⟨.polynomial 71, [74, 73, 29], ⟨149, true, (62189/200000)⟩⟩, ⟨.polynomial 72, [27, 74, 70], ⟨489, true, (335951/1000000)⟩⟩, ⟨.polynomial 73, [73, 72, 34], ⟨569, true, (150491/500000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (150491/500000)⟩, ⟨489, true, (335951/1000000)⟩, ⟨149, true, (62189/200000)⟩, ⟨145, true, (70177/250000)⟩, ⟨139, true, (99231/250000)⟩, ⟨138, true, (338131/1000000)⟩, ⟨359, true, (379919/1000000)⟩, ⟨349, true, (6738/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 5, [89, 16, 48, 56, 63], ⟨234, true, (141313/1000000)⟩⟩, ⟨.polynomial 74, [18, 83, 46, 26, 44], ⟨36, true, (98317/1000000)⟩⟩, ⟨.polynomial 75, [57, 7, 85, 17, 46], ⟨358, true, (77693/500000)⟩⟩, ⟨.polynomial 101, [86, 7, 10, 8, 47], ⟨389, true, (50807/200000)⟩⟩, ⟨.polynomial 9, [19, 85, 10, 86, 65], ⟨356, true, (79511/500000)⟩⟩, ⟨.polynomial 76, [4, 84, 16, 88, 47], ⟨248, true, (39871/250000)⟩⟩, ⟨.polynomial 11, [94, 7, 0, 8, 71], ⟨148, true, (260259/1000000)⟩⟩, ⟨.polynomial 12, [24, 92, 100, 20, 77], ⟨357, true, (28329/200000)⟩⟩]
def state58 : List Endpoint := [⟨357, true, (28329/200000)⟩, ⟨148, true, (260259/1000000)⟩, ⟨248, true, (39871/250000)⟩, ⟨356, true, (79511/500000)⟩, ⟨389, true, (50807/200000)⟩, ⟨358, true, (77693/500000)⟩, ⟨36, true, (98317/1000000)⟩, ⟨234, true, (141313/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [62, 0, 101, 23, 76], ⟨157, true, (94713/1000000)⟩⟩, ⟨.polynomial 78, [24, 88, 6, 12, 68], ⟨345, true, (68251/500000)⟩⟩, ⟨.polynomial 14, [104, 12, 102, 98, 74], ⟨14, true, (76263/500000)⟩⟩, ⟨.polynomial 15, [56, 86, 103, 26, 72], ⟨15, true, (60559/500000)⟩⟩, ⟨.polynomial 79, [99, 12, 98, 48, 38], ⟨269, true, (44203/250000)⟩⟩, ⟨.polynomial 95, [25, 89, 23, 62, 75], ⟨279, true, (89971/500000)⟩⟩, ⟨.polynomial 16, [24, 86, 22, 90, 23], ⟨478, true, (150837/1000000)⟩⟩, ⟨.polynomial 21, [9, 68, 16, 43, 31, 106, 78], ⟨46, true, (6593/40000)⟩⟩]
def state59 : List Endpoint := [⟨46, true, (6593/40000)⟩, ⟨478, true, (150837/1000000)⟩, ⟨279, true, (89971/500000)⟩, ⟨269, true, (44203/250000)⟩, ⟨15, true, (60559/500000)⟩, ⟨14, true, (76263/500000)⟩, ⟨345, true, (68251/500000)⟩, ⟨157, true, (94713/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 80, [91, 14, 20, 30, 22, 46, 59], ⟨69, true, (13501/62500)⟩⟩, ⟨.polynomial 81, [96, 107, 14, 104, 100, 103, 59], ⟨268, true, (13493/125000)⟩⟩, ⟨.polynomial 26, [7, 10, 95, 35, 45, 8, 61], ⟨47, true, (58991/500000)⟩⟩, ⟨.polynomial 28, [12, 100, 20, 101, 21, 60, 76], ⟨346, true, (153289/1000000)⟩⟩, ⟨.polynomial 97, [105, 21, 28, 98, 67, 96, 85], ⟨578, true, (11813/100000)⟩⟩, ⟨.polynomial 102, [104, 53, 22, 40, 17, 98, 67], ⟨178, true, (21371/100000)⟩⟩, ⟨.polynomial 82, [37, 113, 10, 63, 67, 72, 90], ⟨168, true, (122593/1000000)⟩⟩, ⟨.polynomial 83, [13, 0, 26, 64, 38, 47, 67], ⟨568, true, (221127/1000000)⟩⟩]
def state60 : List Endpoint := [⟨568, true, (221127/1000000)⟩, ⟨168, true, (122593/1000000)⟩, ⟨178, true, (21371/100000)⟩, ⟨578, true, (11813/100000)⟩, ⟨346, true, (153289/1000000)⟩, ⟨47, true, (58991/500000)⟩, ⟨268, true, (13493/125000)⟩, ⟨69, true, (13501/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨568, true, (221127/1000000)⟩, ⟨168, true, (122593/1000000)⟩, ⟨178, true, (21371/100000)⟩, ⟨578, true, (11813/100000)⟩, ⟨346, true, (153289/1000000)⟩, ⟨47, true, (58991/500000)⟩, ⟨268, true, (13493/125000)⟩, ⟨69, true, (13501/62500)⟩, ⟨46, true, (6593/40000)⟩, ⟨478, true, (150837/1000000)⟩, ⟨279, true, (89971/500000)⟩, ⟨269, true, (44203/250000)⟩, ⟨15, true, (60559/500000)⟩, ⟨14, true, (76263/500000)⟩, ⟨345, true, (68251/500000)⟩, ⟨157, true, (94713/1000000)⟩, ⟨357, true, (28329/200000)⟩, ⟨148, true, (260259/1000000)⟩, ⟨248, true, (39871/250000)⟩, ⟨356, true, (79511/500000)⟩, ⟨358, true, (77693/500000)⟩, ⟨36, true, (98317/1000000)⟩, ⟨139, true, (99231/250000)⟩, ⟨138, true, (338131/1000000)⟩, ⟨247, true, (348701/1000000)⟩, ⟨245, true, (5673/15625)⟩, ⟨56, true, (346347/1000000)⟩, ⟨135, true, (705899/1000000)⟩, ⟨249, true, (44677/62500)⟩, ⟨35, true, (705899/1000000)⟩, ⟨137, true, (397683/1000000)⟩, ⟨37, true, (382903/1000000)⟩, ⟨347, true, (192941/1000000)⟩, ⟨17, true, (107231/1000000)⟩, ⟨26, true, (130969/1000000)⟩, ⟨167, true, (87317/500000)⟩, ⟨179, true, (24989/200000)⟩, ⟨169, true, (52731/250000)⟩, ⟨469, true, (79897/200000)⟩, ⟨146, true, (238687/1000000)⟩, ⟨368, true, (61393/500000)⟩, ⟨135, false, (863603/1000000)⟩, ⟨134, false, (11239/15625)⟩, ⟨13, true, (121111/1000000)⟩, ⟨379, true, (145291/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 28, 29, 34, 35, 38, 39, 40, 41, 43, 44, 46, 51, 52, 55, 56, 58, 60, 62, 65, 67, 68, 69, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 84, [17, 69, 23, 38, 71, 37, 42], ⟨689, true, (248713/1000000)⟩⟩, ⟨.polynomial 36, [30, 37, 13, 45, 44, 62, 42], ⟨79, true, (135547/1000000)⟩⟩, ⟨.polynomial 37, [29, 62, 25, 63, 22, 38, 49], ⟨379, true, (2911/20000)⟩⟩, ⟨.polynomial 85, [37, 11, 78], ⟨24, true, (194397/500000)⟩⟩, ⟨.polynomial 87, [25, 83, 44], ⟨38, true, (314103/1000000)⟩⟩, ⟨.polynomial 39, [26, 12, 74], ⟨39, true, (407333/1000000)⟩⟩, ⟨.polynomial 40, [11, 87, 74], ⟨45, true, (151991/500000)⟩⟩, ⟨.polynomial 41, [12, 5, 71], ⟨49, true, (346529/1000000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (346529/1000000)⟩, ⟨45, true, (151991/500000)⟩, ⟨39, true, (407333/1000000)⟩, ⟨38, true, (314103/1000000)⟩, ⟨24, true, (194397/500000)⟩, ⟨379, true, (2911/20000)⟩, ⟨79, true, (135547/1000000)⟩, ⟨689, true, (248713/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 88, [86, 19, 77], ⟨239, true, (90703/250000)⟩⟩, ⟨.polynomial 89, [83, 15, 9], ⟨258, true, (422071/1000000)⟩⟩, ⟨.polynomial 90, [14, 80, 49], ⟨134, true, (30311/62500)⟩⟩, ⟨.polynomial 99, [53, 33, 59], ⟨349, false, (31457/40000)⟩⟩, ⟨.polynomial 46, [28, 9, 73], ⟨359, true, (76039/200000)⟩⟩, ⟨.polynomial 48, [83, 53, 14], ⟨138, true, (338379/1000000)⟩⟩, ⟨.polynomial 91, [82, 79, 29], ⟨145, true, (280713/1000000)⟩⟩, ⟨.polynomial 50, [24, 79, 75], ⟨489, true, (336837/1000000)⟩⟩]
def state62 : List Endpoint := [⟨489, true, (336837/1000000)⟩, ⟨145, true, (280713/1000000)⟩, ⟨138, true, (338379/1000000)⟩, ⟨359, true, (76039/200000)⟩, ⟨349, false, (31457/40000)⟩, ⟨134, true, (30311/62500)⟩, ⟨258, true, (422071/1000000)⟩, ⟨239, true, (90703/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [31, 78, 51], ⟨156, true, (362347/1000000)⟩⟩, ⟨.polynomial 55, [29], ⟨13, true, (60559/500000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (719287/1000000)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (32189/62500)⟩⟩, ⟨.polynomial 57, [34], ⟨135, false, (431749/500000)⟩⟩, ⟨.polynomial 57, [48], ⟨345, false, (294101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 97, 30, 56, 17, 99, 93], ⟨368, true, (307/2500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [80, 29, 102, 57, 16, 48, 90], ⟨456, true, (177199/1000000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (177199/1000000)⟩, ⟨368, true, (307/2500)⟩, ⟨345, false, (294101/1000000)⟩, ⟨135, false, (431749/500000)⟩, ⟨145, false, (32189/62500)⟩, ⟨134, false, (719287/1000000)⟩, ⟨13, true, (60559/500000)⟩, ⟨156, true, (362347/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 30, 103, 58, 37, 100, 41], ⟨146, true, (47853/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 31, 104, 59, 30, 49, 34], ⟨467, true, (163271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 32, 105, 60, 18, 54, 10], ⟨469, true, (400481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [84, 33, 106, 61, 25, 37, 87], ⟨679, true, (11529/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 47, 54, 49, 108, 50, 91], ⟨169, true, (213403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [85, 45, 110, 60, 41, 56], ⟨157, true, (47357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 46, 111, 61, 110, 52, 93], ⟨179, true, (12533/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 8, 110, 52, 64, 61, 33], ⟨167, true, (175819/1000000)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (175819/1000000)⟩, ⟨179, true, (12533/100000)⟩, ⟨157, true, (47357/500000)⟩, ⟨169, true, (213403/1000000)⟩, ⟨679, true, (11529/100000)⟩, ⟨469, true, (400481/1000000)⟩, ⟨467, true, (163271/1000000)⟩, ⟨146, true, (47853/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [86, 8, 106, 107, 114, 45, 44], ⟨16, true, (6571/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [86, 97, 43, 57, 51, 17], ⟨478, true, (150949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 9, 104, 38, 117, 30, 116], ⟨26, true, (32811/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 99, 32, 67, 17, 48, 115], ⟨17, true, (53671/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 19, 106, 55, 14, 16], ⟨456, false, (7337/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [86, 8, 106, 107, 64, 24], ⟨356, true, (79531/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [87, 9, 107, 108, 109, 55, 22], ⟨468, true, (76603/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [88, 10, 108, 109, 18, 102], ⟨156, false, (596953/1000000)⟩⟩]
def state65 : List Endpoint := [⟨156, false, (596953/1000000)⟩, ⟨468, true, (76603/500000)⟩, ⟨356, true, (79531/500000)⟩, ⟨456, false, (7337/20000)⟩, ⟨17, true, (53671/500000)⟩, ⟨26, true, (32811/250000)⟩, ⟨478, true, (150949/1000000)⟩, ⟨16, true, (6571/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨156, false, (596953/1000000)⟩, ⟨468, true, (76603/500000)⟩, ⟨356, true, (79531/500000)⟩, ⟨456, false, (7337/20000)⟩, ⟨17, true, (53671/500000)⟩, ⟨26, true, (32811/250000)⟩, ⟨478, true, (150949/1000000)⟩, ⟨16, true, (6571/62500)⟩, ⟨167, true, (175819/1000000)⟩, ⟨179, true, (12533/100000)⟩, ⟨157, true, (47357/500000)⟩, ⟨169, true, (213403/1000000)⟩, ⟨679, true, (11529/100000)⟩, ⟨469, true, (400481/1000000)⟩, ⟨467, true, (163271/1000000)⟩, ⟨146, true, (47853/200000)⟩, ⟨456, true, (177199/1000000)⟩, ⟨368, true, (307/2500)⟩, ⟨345, false, (294101/1000000)⟩, ⟨135, false, (431749/500000)⟩, ⟨134, false, (719287/1000000)⟩, ⟨13, true, (60559/500000)⟩, ⟨138, true, (338379/1000000)⟩, ⟨359, true, (76039/200000)⟩, ⟨349, false, (31457/40000)⟩, ⟨134, true, (30311/62500)⟩, ⟨258, true, (422071/1000000)⟩, ⟨239, true, (90703/250000)⟩, ⟨39, true, (407333/1000000)⟩, ⟨38, true, (314103/1000000)⟩, ⟨379, true, (2911/20000)⟩, ⟨689, true, (248713/1000000)⟩, ⟨568, true, (221127/1000000)⟩, ⟨168, true, (122593/1000000)⟩, ⟨178, true, (21371/100000)⟩, ⟨578, true, (11813/100000)⟩, ⟨346, true, (153289/1000000)⟩, ⟨268, true, (13493/125000)⟩, ⟨69, true, (13501/62500)⟩, ⟨15, true, (60559/500000)⟩, ⟨345, true, (68251/500000)⟩, ⟨248, true, (39871/250000)⟩, ⟨139, true, (99231/250000)⟩, ⟨56, true, (346347/1000000)⟩, ⟨135, true, (705899/1000000)⟩, ⟨35, true, (705899/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 27, 28, 29, 30, 31, 34, 35, 37, 39, 40, 41, 42, 43, 44, 46, 47, 52, 54, 58, 62, 66, 67, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 9, 65, 66, 1, 33, 31], ⟨678, true, (19517/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 64, 11, 41, 26, 37], ⟨347, true, (96727/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 36, 37, 12, 45, 9, 82], ⟨67, true, (162429/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [50, 64, 65, 38, 48, 32, 31], ⟨37, true, (383601/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 65, 66, 39, 48, 26, 46], ⟨137, true, (398569/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 66, 67, 40, 7, 22, 75], ⟨367, true, (106057/1000000)⟩⟩, ⟨.polynomial 59, [0, 69], ⟨35, true, (705907/1000000)⟩⟩, ⟨.polynomial 60, [80, 19], ⟨249, true, (35757/50000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (35757/50000)⟩, ⟨35, true, (705907/1000000)⟩, ⟨367, true, (106057/1000000)⟩, ⟨137, true, (398569/1000000)⟩, ⟨37, true, (383601/1000000)⟩, ⟨67, true, (162429/1000000)⟩, ⟨347, true, (96727/500000)⟩, ⟨678, true, (19517/125000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 61, [2, 71], ⟨135, true, (705907/1000000)⟩⟩, ⟨.polynomial 63, [91, 6, 72], ⟨56, true, (348429/1000000)⟩⟩, ⟨.polynomial 64, [89, 85, 12], ⟨235, true, (172531/500000)⟩⟩, ⟨.polynomial 92, [90, 84, 5], ⟨237, true, (292057/1000000)⟩⟩, ⟨.polynomial 65, [88, 87, 28], ⟨245, true, (363199/1000000)⟩⟩, ⟨.polynomial 66, [89, 86, 27], ⟨247, true, (349271/1000000)⟩⟩, ⟨.polynomial 100, [68, 0, 79], ⟨279, false, (86819/200000)⟩⟩, ⟨.polynomial 67, [88, 52, 14], ⟨278, true, (8927/25000)⟩⟩]
def state67 : List Endpoint := [⟨278, true, (8927/25000)⟩, ⟨279, false, (86819/200000)⟩, ⟨247, true, (349271/1000000)⟩, ⟨245, true, (363199/1000000)⟩, ⟨237, true, (292057/1000000)⟩, ⟨235, true, (172531/500000)⟩, ⟨56, true, (348429/1000000)⟩, ⟨135, true, (705907/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 2, [14, 46, 81], ⟨349, true, (108001/250000)⟩⟩, ⟨.polynomial 69, [88, 34, 50], ⟨138, true, (338393/1000000)⟩⟩, ⟨.polynomial 70, [89, 88, 29], ⟨139, true, (399403/1000000)⟩⟩, ⟨.polynomial 93, [88, 85, 29], ⟨145, true, (140357/500000)⟩⟩, ⟨.polynomial 71, [86, 85, 29], ⟨149, true, (31133/100000)⟩⟩, ⟨.polynomial 72, [27, 86, 82], ⟨489, true, (336949/1000000)⟩⟩, ⟨.polynomial 73, [85, 84, 34], ⟨569, true, (30129/100000)⟩⟩, ⟨.polynomial 5, [101, 15, 50, 64, 75], ⟨234, true, (35479/250000)⟩⟩]
def state68 : List Endpoint := [⟨234, true, (35479/250000)⟩, ⟨569, true, (30129/100000)⟩, ⟨489, true, (336949/1000000)⟩, ⟨149, true, (31133/100000)⟩, ⟨145, true, (140357/500000)⟩, ⟨139, true, (399403/1000000)⟩, ⟨138, true, (338393/1000000)⟩, ⟨349, true, (108001/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 74, [17, 95, 45, 26, 43], ⟨36, true, (98337/1000000)⟩⟩, ⟨.polynomial 75, [65, 7, 97, 16, 45], ⟨358, true, (4859/31250)⟩⟩, ⟨.polynomial 101, [98, 7, 9, 8, 46], ⟨389, true, (254879/1000000)⟩⟩, ⟨.polynomial 9, [18, 97, 50, 98, 77], ⟨356, true, (159063/1000000)⟩⟩, ⟨.polynomial 76, [4, 96, 15, 100, 46], ⟨248, true, (79863/500000)⟩⟩, ⟨.polynomial 11, [106, 7, 0, 8, 83], ⟨148, true, (13051/50000)⟩⟩, ⟨.polynomial 12, [23, 104, 112, 19, 89], ⟨357, true, (35413/250000)⟩⟩, ⟨.polynomial 77, [70, 0, 113, 22, 88], ⟨157, true, (23679/250000)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (23679/250000)⟩, ⟨357, true, (35413/250000)⟩, ⟨148, true, (13051/50000)⟩, ⟨248, true, (79863/500000)⟩, ⟨356, true, (159063/1000000)⟩, ⟨389, true, (254879/1000000)⟩, ⟨358, true, (4859/31250)⟩, ⟨36, true, (98337/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 78, [23, 100, 6, 12, 80], ⟨345, true, (6827/50000)⟩⟩, ⟨.polynomial 14, [116, 12, 114, 110, 86], ⟨14, true, (30519/200000)⟩⟩, ⟨.polynomial 15, [55, 98, 115, 25, 84], ⟨15, true, (757/6250)⟩⟩, ⟨.polynomial 79, [111, 12, 110, 48, 38], ⟨269, true, (35581/200000)⟩⟩, ⟨.polynomial 95, [24, 101, 22, 66, 87], ⟨279, true, (36069/200000)⟩⟩, ⟨.polynomial 16, [23, 98, 21, 102, 22], ⟨478, true, (151327/1000000)⟩⟩, ⟨.polynomial 21, [9, 76, 16, 43, 30, 118, 90], ⟨46, true, (82861/500000)⟩⟩, ⟨.polynomial 80, [103, 14, 20, 29, 62, 46, 58], ⟨69, true, (54511/250000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (54511/250000)⟩, ⟨46, true, (82861/500000)⟩, ⟨478, true, (151327/1000000)⟩, ⟨279, true, (36069/200000)⟩, ⟨269, true, (35581/200000)⟩, ⟨15, true, (757/6250)⟩, ⟨14, true, (30519/200000)⟩, ⟨345, true, (6827/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨69, true, (54511/250000)⟩, ⟨46, true, (82861/500000)⟩, ⟨478, true, (151327/1000000)⟩, ⟨279, true, (36069/200000)⟩, ⟨269, true, (35581/200000)⟩, ⟨15, true, (757/6250)⟩, ⟨14, true, (30519/200000)⟩, ⟨345, true, (6827/50000)⟩, ⟨157, true, (23679/250000)⟩, ⟨357, true, (35413/250000)⟩, ⟨148, true, (13051/50000)⟩, ⟨248, true, (79863/500000)⟩, ⟨356, true, (159063/1000000)⟩, ⟨389, true, (254879/1000000)⟩, ⟨358, true, (4859/31250)⟩, ⟨36, true, (98337/1000000)⟩, ⟨489, true, (336949/1000000)⟩, ⟨149, true, (31133/100000)⟩, ⟨145, true, (140357/500000)⟩, ⟨139, true, (399403/1000000)⟩, ⟨138, true, (338393/1000000)⟩, ⟨278, true, (8927/25000)⟩, ⟨247, true, (349271/1000000)⟩, ⟨245, true, (363199/1000000)⟩, ⟨56, true, (348429/1000000)⟩, ⟨135, true, (705907/1000000)⟩, ⟨249, true, (35757/50000)⟩, ⟨35, true, (705907/1000000)⟩, ⟨137, true, (398569/1000000)⟩, ⟨37, true, (383601/1000000)⟩, ⟨347, true, (96727/500000)⟩, ⟨468, true, (76603/500000)⟩, ⟨17, true, (53671/500000)⟩, ⟨26, true, (32811/250000)⟩, ⟨167, true, (175819/1000000)⟩, ⟨179, true, (12533/100000)⟩, ⟨169, true, (213403/1000000)⟩, ⟨469, true, (400481/1000000)⟩, ⟨146, true, (47853/200000)⟩, ⟨368, true, (307/2500)⟩, ⟨345, false, (294101/1000000)⟩, ⟨135, false, (431749/500000)⟩, ⟨134, false, (719287/1000000)⟩, ⟨13, true, (60559/500000)⟩, ⟨349, false, (31457/40000)⟩, ⟨258, true, (422071/1000000)⟩, ⟨379, true, (2911/20000)⟩, ⟨568, true, (221127/1000000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 32, 33, 35, 36, 38, 41, 44, 45, 48, 49, 51, 53, 55, 57, 58, 59, 60, 61, 64, 66, 70, 72, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 81, [70, 81, 14, 78, 74, 77, 40], ⟨268, true, (6749/62500)⟩⟩, ⟨.polynomial 26, [7, 10, 69, 28, 33, 8, 42], ⟨47, true, (7377/62500)⟩⟩, ⟨.polynomial 28, [12, 74, 18, 75, 19, 41, 50], ⟨346, true, (153641/1000000)⟩⟩, ⟨.polynomial 97, [79, 19, 24, 72, 48, 70, 59], ⟨578, true, (2961/25000)⟩⟩, ⟨.polynomial 102, [78, 39, 20, 32, 17, 72, 48], ⟨178, true, (215731/1000000)⟩⟩, ⟨.polynomial 82, [30, 87, 10, 44, 48, 52, 64], ⟨168, true, (122739/1000000)⟩⟩, ⟨.polynomial 83, [13, 0, 24, 45, 31, 37, 48], ⟨568, true, (11079/50000)⟩⟩, ⟨.polynomial 84, [17, 79, 27, 44, 81, 43, 49], ⟨689, true, (249749/1000000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (249749/1000000)⟩, ⟨568, true, (11079/50000)⟩, ⟨168, true, (122739/1000000)⟩, ⟨178, true, (215731/1000000)⟩, ⟨578, true, (2961/25000)⟩, ⟨346, true, (153641/1000000)⟩, ⟨47, true, (7377/62500)⟩, ⟨268, true, (6749/62500)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 36, [35, 43, 13, 54, 51, 72, 49], ⟨79, true, (135917/1000000)⟩⟩, ⟨.polynomial 37, [34, 72, 29, 73, 23, 44, 59], ⟨379, true, (18209/125000)⟩⟩, ⟨.polynomial 85, [43, 11, 88], ⟨24, true, (194983/500000)⟩⟩, ⟨.polynomial 87, [26, 93, 50], ⟨38, true, (314137/1000000)⟩⟩, ⟨.polynomial 39, [27, 12, 84], ⟨39, true, (409381/1000000)⟩⟩, ⟨.polynomial 40, [11, 97, 84], ⟨45, true, (9501/31250)⟩⟩, ⟨.polynomial 41, [12, 5, 81], ⟨49, true, (346949/1000000)⟩⟩, ⟨.polynomial 88, [96, 19, 87], ⟨239, true, (72781/200000)⟩⟩]
def state72 : List Endpoint := [⟨239, true, (72781/200000)⟩, ⟨49, true, (346949/1000000)⟩, ⟨45, true, (9501/31250)⟩, ⟨39, true, (409381/1000000)⟩, ⟨38, true, (314137/1000000)⟩, ⟨24, true, (194983/500000)⟩, ⟨379, true, (18209/125000)⟩, ⟨79, true, (135917/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 89, [93, 15, 9], ⟨258, true, (105641/250000)⟩⟩, ⟨.polynomial 90, [14, 90, 55], ⟨134, true, (242953/500000)⟩⟩, ⟨.polynomial 99, [60, 37, 69], ⟨349, false, (783937/1000000)⟩⟩, ⟨.polynomial 46, [28, 9, 83], ⟨359, true, (95081/250000)⟩⟩, ⟨.polynomial 48, [93, 59, 14], ⟨138, true, (338539/1000000)⟩⟩, ⟨.polynomial 91, [92, 89, 29], ⟨145, true, (70179/250000)⟩⟩, ⟨.polynomial 50, [24, 89, 85], ⟨489, true, (337327/1000000)⟩⟩, ⟨.polynomial 51, [31, 88, 57], ⟨156, true, (72707/200000)⟩⟩]
def state73 : List Endpoint := [⟨156, true, (72707/200000)⟩, ⟨489, true, (337327/1000000)⟩, ⟨145, true, (70179/250000)⟩, ⟨138, true, (338539/1000000)⟩, ⟨359, true, (95081/250000)⟩, ⟨349, false, (783937/1000000)⟩, ⟨134, true, (242953/500000)⟩, ⟨258, true, (105641/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 55, [29], ⟨13, true, (757/6250)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (179821/250000)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (257047/500000)⟩⟩, ⟨.polynomial 57, [34], ⟨135, false, (43173/50000)⟩⟩, ⟨.polynomial 57, [53], ⟨345, false, (294093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 107, 30, 62, 17, 109, 103], ⟨368, true, (24561/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 29, 112, 63, 16, 53, 100], ⟨456, true, (44311/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 30, 113, 64, 37, 110, 41], ⟨146, true, (47907/200000)⟩⟩]
def state74 : List Endpoint := [⟨146, true, (47907/200000)⟩, ⟨456, true, (44311/250000)⟩, ⟨368, true, (24561/200000)⟩, ⟨345, false, (294093/1000000)⟩, ⟨135, false, (43173/50000)⟩, ⟨145, false, (257047/500000)⟩, ⟨134, false, (179821/250000)⟩, ⟨13, true, (757/6250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 31, 114, 65, 30, 54, 34], ⟨467, true, (163523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 32, 115, 66, 18, 59, 10], ⟨469, true, (12529/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [94, 33, 116, 67, 25, 37, 97], ⟨679, true, (115429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 47, 59, 50, 118, 54, 101], ⟨169, true, (43023/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 45, 120, 65, 119, 55, 102], ⟨179, true, (62797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [95, 7, 119, 52, 69, 65, 32], ⟨167, true, (17641/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [95, 7, 115, 116, 123, 44, 43], ⟨16, true, (52573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [95, 106, 42, 61, 50, 16], ⟨478, true, (15139/100000)⟩⟩]
def state75 : List Endpoint := [⟨478, true, (15139/100000)⟩, ⟨16, true, (52573/500000)⟩, ⟨167, true, (17641/100000)⟩, ⟨179, true, (62797/500000)⟩, ⟨169, true, (43023/200000)⟩, ⟨679, true, (115429/1000000)⟩, ⟨469, true, (12529/31250)⟩, ⟨467, true, (163523/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨478, true, (15139/100000)⟩, ⟨16, true, (52573/500000)⟩, ⟨167, true, (17641/100000)⟩, ⟨179, true, (62797/500000)⟩, ⟨169, true, (43023/200000)⟩, ⟨679, true, (115429/1000000)⟩, ⟨469, true, (12529/31250)⟩, ⟨467, true, (163523/1000000)⟩, ⟨146, true, (47907/200000)⟩, ⟨456, true, (44311/250000)⟩, ⟨368, true, (24561/200000)⟩, ⟨345, false, (294093/1000000)⟩, ⟨135, false, (43173/50000)⟩, ⟨145, false, (257047/500000)⟩, ⟨134, false, (179821/250000)⟩, ⟨13, true, (757/6250)⟩, ⟨156, true, (72707/200000)⟩, ⟨489, true, (337327/1000000)⟩, ⟨145, true, (70179/250000)⟩, ⟨138, true, (338539/1000000)⟩, ⟨359, true, (95081/250000)⟩, ⟨349, false, (783937/1000000)⟩, ⟨134, true, (242953/500000)⟩, ⟨258, true, (105641/250000)⟩, ⟨239, true, (72781/200000)⟩, ⟨39, true, (409381/1000000)⟩, ⟨38, true, (314137/1000000)⟩, ⟨24, true, (194983/500000)⟩, ⟨379, true, (18209/125000)⟩, ⟨689, true, (249749/1000000)⟩, ⟨568, true, (11079/50000)⟩, ⟨168, true, (122739/1000000)⟩, ⟨178, true, (215731/1000000)⟩, ⟨578, true, (2961/25000)⟩, ⟨346, true, (153641/1000000)⟩, ⟨268, true, (6749/62500)⟩, ⟨69, true, (54511/250000)⟩, ⟨15, true, (757/6250)⟩, ⟨14, true, (30519/200000)⟩, ⟨345, true, (6827/50000)⟩, ⟨157, true, (23679/250000)⟩, ⟨148, true, (13051/50000)⟩, ⟨248, true, (79863/500000)⟩, ⟨356, true, (159063/1000000)⟩, ⟨139, true, (399403/1000000)⟩, ⟨56, true, (348429/1000000)⟩, ⟨135, true, (705907/1000000)⟩, ⟨35, true, (705907/1000000)⟩, ⟨347, true, (96727/500000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 45, 46, 47, 48, 50, 51, 52, 59, 64, 65, 67, 70, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 74, 34, 87, 27, 86], ⟨26, true, (32849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [22, 69, 29, 49, 16, 39, 85], ⟨17, true, (107409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 18, 76, 45, 13, 15], ⟨456, false, (183049/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 7, 76, 77, 49, 23], ⟨356, true, (79541/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 8, 77, 78, 79, 45, 21], ⟨468, true, (153389/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 9, 78, 79, 17, 72], ⟨156, false, (298463/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 9, 74, 75, 1, 37, 35], ⟨678, true, (19561/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 73, 47, 46, 29, 41], ⟨347, true, (48421/250000)⟩⟩]
def state76 : List Endpoint := [⟨347, true, (48421/250000)⟩, ⟨678, true, (19561/125000)⟩, ⟨156, false, (298463/500000)⟩, ⟨468, true, (153389/1000000)⟩, ⟨356, true, (79541/500000)⟩, ⟨456, false, (183049/500000)⟩, ⟨17, true, (107409/1000000)⟩, ⟨26, true, (32849/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 40, 41, 48, 53, 9, 91], ⟨67, true, (40909/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 73, 74, 42, 56, 35, 34], ⟨37, true, (384023/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 74, 75, 43, 56, 29, 54], ⟨137, true, (399137/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 75, 76, 44, 7, 21, 84], ⟨367, true, (106061/1000000)⟩⟩, ⟨.polynomial 59, [0, 78], ⟨35, true, (705911/1000000)⟩⟩, ⟨.polynomial 60, [89, 18], ⟨249, true, (715279/1000000)⟩⟩, ⟨.polynomial 61, [2, 80], ⟨135, true, (705911/1000000)⟩⟩, ⟨.polynomial 63, [100, 6, 81], ⟨56, true, (87409/250000)⟩⟩]
def state77 : List Endpoint := [⟨56, true, (87409/250000)⟩, ⟨135, true, (705911/1000000)⟩, ⟨249, true, (715279/1000000)⟩, ⟨35, true, (705911/1000000)⟩, ⟨367, true, (106061/1000000)⟩, ⟨137, true, (399137/1000000)⟩, ⟨37, true, (384023/1000000)⟩, ⟨67, true, (40909/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 64, [98, 94, 12], ⟨235, true, (172541/500000)⟩⟩, ⟨.polynomial 92, [99, 93, 5], ⟨237, true, (292061/1000000)⟩⟩, ⟨.polynomial 65, [97, 96, 27], ⟨245, true, (90811/250000)⟩⟩, ⟨.polynomial 66, [98, 95, 26], ⟨247, true, (349523/1000000)⟩⟩, ⟨.polynomial 100, [77, 0, 88], ⟨279, false, (433843/1000000)⟩⟩, ⟨.polynomial 67, [97, 56, 14], ⟨278, true, (11171/31250)⟩⟩, ⟨.polynomial 2, [14, 50, 90], ⟨349, true, (108089/250000)⟩⟩, ⟨.polynomial 69, [97, 33, 54], ⟨138, true, (21159/62500)⟩⟩]
def state78 : List Endpoint := [⟨138, true, (21159/62500)⟩, ⟨349, true, (108089/250000)⟩, ⟨278, true, (11171/31250)⟩, ⟨279, false, (433843/1000000)⟩, ⟨247, true, (349523/1000000)⟩, ⟨245, true, (90811/250000)⟩, ⟨237, true, (292061/1000000)⟩, ⟨235, true, (172541/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 70, [98, 97, 28], ⟨139, true, (80223/200000)⟩⟩, ⟨.polynomial 71, [94, 93, 28], ⟨149, true, (155797/500000)⟩⟩, ⟨.polynomial 72, [26, 94, 90], ⟨489, true, (33739/100000)⟩⟩, ⟨.polynomial 73, [93, 92, 32], ⟨569, true, (301429/1000000)⟩⟩, ⟨.polynomial 5, [109, 14, 52, 70, 83], ⟨234, true, (14223/100000)⟩⟩, ⟨.polynomial 74, [16, 103, 44, 25, 41], ⟨36, true, (19669/200000)⟩⟩, ⟨.polynomial 75, [69, 6, 105, 15, 44], ⟨358, true, (31107/200000)⟩⟩, ⟨.polynomial 101, [106, 6, 8, 7, 45], ⟨389, true, (127679/500000)⟩⟩]
def state79 : List Endpoint := [⟨389, true, (127679/500000)⟩, ⟨358, true, (31107/200000)⟩, ⟨36, true, (19669/200000)⟩, ⟨234, true, (14223/100000)⟩, ⟨569, true, (301429/1000000)⟩, ⟨489, true, (33739/100000)⟩, ⟨149, true, (155797/500000)⟩, ⟨139, true, (80223/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨389, true, (127679/500000)⟩, ⟨358, true, (31107/200000)⟩, ⟨36, true, (19669/200000)⟩, ⟨234, true, (14223/100000)⟩, ⟨569, true, (301429/1000000)⟩, ⟨489, true, (33739/100000)⟩, ⟨149, true, (155797/500000)⟩, ⟨139, true, (80223/200000)⟩, ⟨138, true, (21159/62500)⟩, ⟨278, true, (11171/31250)⟩, ⟨279, false, (433843/1000000)⟩, ⟨247, true, (349523/1000000)⟩, ⟨245, true, (90811/250000)⟩, ⟨237, true, (292061/1000000)⟩, ⟨235, true, (172541/500000)⟩, ⟨56, true, (87409/250000)⟩, ⟨135, true, (705911/1000000)⟩, ⟨249, true, (715279/1000000)⟩, ⟨35, true, (705911/1000000)⟩, ⟨137, true, (399137/1000000)⟩, ⟨37, true, (384023/1000000)⟩, ⟨347, true, (48421/250000)⟩, ⟨468, true, (153389/1000000)⟩, ⟨456, false, (183049/500000)⟩, ⟨17, true, (107409/1000000)⟩, ⟨26, true, (32849/250000)⟩, ⟨16, true, (52573/500000)⟩, ⟨167, true, (17641/100000)⟩, ⟨179, true, (62797/500000)⟩, ⟨169, true, (43023/200000)⟩, ⟨469, true, (12529/31250)⟩, ⟨146, true, (47907/200000)⟩, ⟨368, true, (24561/200000)⟩, ⟨345, false, (294093/1000000)⟩, ⟨135, false, (43173/50000)⟩, ⟨134, false, (179821/250000)⟩, ⟨13, true, (757/6250)⟩, ⟨145, true, (70179/250000)⟩, ⟨359, true, (95081/250000)⟩, ⟨349, false, (783937/1000000)⟩, ⟨258, true, (105641/250000)⟩, ⟨379, true, (18209/125000)⟩, ⟨568, true, (11079/50000)⟩, ⟨69, true, (54511/250000)⟩, ⟨15, true, (757/6250)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 42, 43, 44, 46, 47, 50, 52, 53, 55, 60, 62, 68, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 9, [16, 69, 38, 70, 49], ⟨356, true, (159083/1000000)⟩⟩, ⟨.polynomial 76, [4, 68, 13, 72, 34], ⟨248, true, (39961/250000)⟩⟩, ⟨.polynomial 11, [78, 7, 0, 8, 55], ⟨148, true, (130689/500000)⟩⟩, ⟨.polynomial 12, [21, 76, 84, 17, 61], ⟨357, true, (28331/200000)⟩⟩, ⟨.polynomial 77, [48, 0, 85, 20, 60], ⟨157, true, (94717/1000000)⟩⟩, ⟨.polynomial 78, [21, 72, 6, 42, 52], ⟨345, true, (136557/1000000)⟩⟩, ⟨.polynomial 14, [88, 12, 86, 82, 58], ⟨14, true, (152643/1000000)⟩⟩, ⟨.polynomial 15, [43, 70, 87, 23, 56], ⟨15, true, (121121/1000000)⟩⟩]
def state80 : List Endpoint := [⟨15, true, (121121/1000000)⟩, ⟨14, true, (152643/1000000)⟩, ⟨345, true, (136557/1000000)⟩, ⟨157, true, (94717/1000000)⟩, ⟨357, true, (28331/200000)⟩, ⟨148, true, (130689/500000)⟩, ⟨248, true, (39961/250000)⟩, ⟨356, true, (159083/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 79, [83, 12, 82, 38, 31], ⟨269, true, (178419/1000000)⟩⟩, ⟨.polynomial 95, [22, 73, 20, 50, 59], ⟨279, true, (180529/1000000)⟩⟩, ⟨.polynomial 16, [21, 70, 19, 74, 20], ⟨478, true, (151553/1000000)⟩⟩, ⟨.polynomial 21, [9, 54, 16, 36, 28, 90, 62], ⟨46, true, (166261/1000000)⟩⟩, ⟨.polynomial 80, [75, 14, 19, 27, 50, 38, 46], ⟨69, true, (109663/500000)⟩⟩, ⟨.polynomial 81, [80, 91, 14, 88, 84, 87, 46], ⟨268, true, (54001/500000)⟩⟩, ⟨.polynomial 26, [7, 10, 79, 32, 38, 8, 48], ⟨47, true, (118059/1000000)⟩⟩, ⟨.polynomial 28, [12, 84, 20, 85, 21, 47, 60], ⟨346, true, (153819/1000000)⟩⟩]
def state81 : List Endpoint := [⟨346, true, (153819/1000000)⟩, ⟨47, true, (118059/1000000)⟩, ⟨268, true, (54001/500000)⟩, ⟨69, true, (109663/500000)⟩, ⟨46, true, (166261/1000000)⟩, ⟨478, true, (151553/1000000)⟩, ⟨279, true, (180529/1000000)⟩, ⟨269, true, (178419/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 97, [89, 21, 25, 82, 56, 80, 69], ⟨578, true, (118581/1000000)⟩⟩, ⟨.polynomial 102, [88, 45, 22, 36, 17, 82, 56], ⟨178, true, (216973/1000000)⟩⟩, ⟨.polynomial 82, [34, 97, 10, 50, 54, 60, 74], ⟨168, true, (122803/1000000)⟩⟩, ⟨.polynomial 83, [13, 0, 56, 51, 35, 41, 54], ⟨568, true, (110889/500000)⟩⟩, ⟨.polynomial 84, [17, 89, 28, 50, 91, 49, 55], ⟨689, true, (31289/125000)⟩⟩, ⟨.polynomial 36, [39, 49, 13, 62, 57, 82, 55], ⟨79, true, (136157/1000000)⟩⟩, ⟨.polynomial 37, [38, 82, 30, 83, 23, 50, 69], ⟨379, true, (36437/250000)⟩⟩, ⟨.polynomial 85, [48, 11, 98], ⟨24, true, (390657/1000000)⟩⟩]
def state82 : List Endpoint := [⟨24, true, (390657/1000000)⟩, ⟨379, true, (36437/250000)⟩, ⟨79, true, (136157/1000000)⟩, ⟨689, true, (31289/125000)⟩, ⟨568, true, (110889/500000)⟩, ⟨168, true, (122803/1000000)⟩, ⟨178, true, (216973/1000000)⟩, ⟨578, true, (118581/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 87, [26, 103, 56], ⟨38, true, (6283/20000)⟩⟩, ⟨.polynomial 39, [27, 12, 94], ⟨39, true, (410671/1000000)⟩⟩, ⟨.polynomial 40, [11, 107, 94], ⟨45, true, (304059/1000000)⟩⟩, ⟨.polynomial 41, [12, 5, 91], ⟨49, true, (21701/62500)⟩⟩, ⟨.polynomial 88, [106, 19, 97], ⟨239, true, (364419/1000000)⟩⟩, ⟨.polynomial 89, [103, 15, 9], ⟨258, true, (21139/50000)⟩⟩, ⟨.polynomial 90, [14, 100, 61], ⟨134, true, (243177/500000)⟩⟩, ⟨.polynomial 99, [66, 38, 79], ⟨349, false, (391111/500000)⟩⟩]
def state83 : List Endpoint := [⟨349, false, (391111/500000)⟩, ⟨134, true, (243177/500000)⟩, ⟨258, true, (21139/50000)⟩, ⟨239, true, (364419/1000000)⟩, ⟨49, true, (21701/62500)⟩, ⟨45, true, (304059/1000000)⟩, ⟨39, true, (410671/1000000)⟩, ⟨38, true, (6283/20000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 46, [28, 9, 93], ⟨359, true, (380403/1000000)⟩⟩, ⟨.polynomial 48, [103, 65, 14], ⟨138, true, (21163/62500)⟩⟩, ⟨.polynomial 91, [102, 99, 29], ⟨145, true, (280717/1000000)⟩⟩, ⟨.polynomial 50, [24, 99, 95], ⟨489, true, (337553/1000000)⟩⟩, ⟨.polynomial 51, [31, 98, 63], ⟨156, true, (364127/1000000)⟩⟩, ⟨.polynomial 55, [29], ⟨13, true, (121121/1000000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (719283/1000000)⟩⟩, ⟨.polynomial 56, [8], ⟨145, false, (256823/500000)⟩⟩]
def state84 : List Endpoint := [⟨145, false, (256823/500000)⟩, ⟨134, false, (719283/1000000)⟩, ⟨13, true, (121121/1000000)⟩, ⟨156, true, (364127/1000000)⟩, ⟨489, true, (337553/1000000)⟩, ⟨145, true, (280717/1000000)⟩, ⟨138, true, (21163/62500)⟩, ⟨359, true, (380403/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨145, false, (256823/500000)⟩, ⟨134, false, (719283/1000000)⟩, ⟨13, true, (121121/1000000)⟩, ⟨156, true, (364127/1000000)⟩, ⟨489, true, (337553/1000000)⟩, ⟨145, true, (280717/1000000)⟩, ⟨138, true, (21163/62500)⟩, ⟨359, true, (380403/1000000)⟩, ⟨349, false, (391111/500000)⟩, ⟨134, true, (243177/500000)⟩, ⟨258, true, (21139/50000)⟩, ⟨239, true, (364419/1000000)⟩, ⟨49, true, (21701/62500)⟩, ⟨45, true, (304059/1000000)⟩, ⟨39, true, (410671/1000000)⟩, ⟨38, true, (6283/20000)⟩, ⟨24, true, (390657/1000000)⟩, ⟨379, true, (36437/250000)⟩, ⟨79, true, (136157/1000000)⟩, ⟨689, true, (31289/125000)⟩, ⟨568, true, (110889/500000)⟩, ⟨168, true, (122803/1000000)⟩, ⟨178, true, (216973/1000000)⟩, ⟨578, true, (118581/1000000)⟩, ⟨346, true, (153819/1000000)⟩, ⟨47, true, (118059/1000000)⟩, ⟨268, true, (54001/500000)⟩, ⟨69, true, (109663/500000)⟩, ⟨46, true, (166261/1000000)⟩, ⟨478, true, (151553/1000000)⟩, ⟨279, true, (180529/1000000)⟩, ⟨15, true, (121121/1000000)⟩, ⟨14, true, (152643/1000000)⟩, ⟨345, true, (136557/1000000)⟩, ⟨157, true, (94717/1000000)⟩, ⟨357, true, (28331/200000)⟩, ⟨148, true, (130689/500000)⟩, ⟨248, true, (39961/250000)⟩, ⟨356, true, (159083/1000000)⟩, ⟨36, true, (19669/200000)⟩, ⟨139, true, (80223/200000)⟩, ⟨247, true, (349523/1000000)⟩, ⟨245, true, (90811/250000)⟩, ⟨56, true, (87409/250000)⟩, ⟨135, true, (705911/1000000)⟩, ⟨249, true, (715279/1000000)⟩, ⟨35, true, (705911/1000000)⟩, ⟨137, true, (399137/1000000)⟩, ⟨37, true, (384023/1000000)⟩, ⟨347, true, (48421/250000)⟩, ⟨17, true, (107409/1000000)⟩, ⟨26, true, (32849/250000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨149, false, (92810513407/200000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 47, 51, 52, 55, 56, 57, 58, 59, 60, 61, 64, 65, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 57, [33], ⟨135, false, (863443/1000000)⟩⟩, ⟨.polynomial 57, [45], ⟨345, false, (294089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 84, 30, 53, 17, 86, 80], ⟨368, true, (122807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 29, 89, 54, 16, 45, 77], ⟨456, true, (177263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 30, 90, 55, 36, 87, 40], ⟨146, true, (59919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 31, 91, 56, 30, 46, 34], ⟨467, true, (81821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [70, 32, 92, 57, 18, 51, 10], ⟨469, true, (100287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [71, 33, 93, 58, 25, 37, 74], ⟨679, true, (57753/500000)⟩⟩]
def state85 : List Endpoint := [⟨679, true, (57753/500000)⟩, ⟨469, true, (100287/250000)⟩, ⟨467, true, (81821/500000)⟩, ⟨146, true, (59919/250000)⟩, ⟨456, true, (177263/1000000)⟩, ⟨368, true, (122807/1000000)⟩, ⟨345, false, (294089/1000000)⟩, ⟨135, false, (863443/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 46, 51, 47, 95, 48, 78], ⟨169, true, (108111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 44, 97, 57, 96, 49, 79], ⟨179, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 7, 96, 49, 60, 57, 32], ⟨167, true, (7071/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 7, 92, 93, 100, 43, 42], ⟨16, true, (105153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [72, 83, 42, 53, 49, 16], ⟨478, true, (151589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 90, 37, 103, 29, 102], ⟨26, true, (26297/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [22, 85, 31, 63, 16, 46, 101], ⟨17, true, (1679/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 18, 92, 53, 13, 15], ⟨456, false, (91433/250000)⟩⟩]
def state86 : List Endpoint := [⟨456, false, (91433/250000)⟩, ⟨17, true, (1679/15625)⟩, ⟨26, true, (26297/200000)⟩, ⟨478, true, (151589/1000000)⟩, ⟨16, true, (105153/1000000)⟩, ⟨167, true, (7071/40000)⟩, ⟨179, true, (7861/62500)⟩, ⟨169, true, (108111/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [72, 7, 92, 93, 60, 23], ⟨356, true, (79547/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 8, 93, 94, 95, 53, 21], ⟨468, true, (6139/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [74, 9, 94, 95, 17, 88], ⟨156, false, (298457/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 9, 90, 91, 1, 40, 38], ⟨678, true, (15667/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 89, 54, 53, 29, 44], ⟨347, true, (96897/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 43, 44, 55, 64, 9, 107], ⟨67, true, (82181/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [75, 89, 90, 45, 68, 37, 36], ⟨37, true, (384277/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [76, 90, 91, 46, 67, 29, 63], ⟨137, true, (49937/125000)⟩⟩]
def state87 : List Endpoint := [⟨137, true, (49937/125000)⟩, ⟨37, true, (384277/1000000)⟩, ⟨67, true, (82181/500000)⟩, ⟨347, true, (96897/500000)⟩, ⟨678, true, (15667/100000)⟩, ⟨156, false, (298457/500000)⟩, ⟨468, true, (6139/40000)⟩, ⟨356, true, (79547/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨137, true, (49937/125000)⟩, ⟨37, true, (384277/1000000)⟩, ⟨67, true, (82181/500000)⟩, ⟨347, true, (96897/500000)⟩, ⟨678, true, (15667/100000)⟩, ⟨356, true, (79547/500000)⟩, ⟨456, false, (91433/250000)⟩, ⟨17, true, (1679/15625)⟩, ⟨26, true, (26297/200000)⟩, ⟨478, true, (151589/1000000)⟩, ⟨167, true, (7071/40000)⟩, ⟨179, true, (7861/62500)⟩, ⟨169, true, (108111/500000)⟩, ⟨679, true, (57753/500000)⟩, ⟨469, true, (100287/250000)⟩, ⟨467, true, (81821/500000)⟩, ⟨146, true, (59919/250000)⟩, ⟨456, true, (177263/1000000)⟩, ⟨368, true, (122807/1000000)⟩, ⟨345, false, (294089/1000000)⟩, ⟨135, false, (863443/1000000)⟩, ⟨134, false, (719283/1000000)⟩, ⟨13, true, (121121/1000000)⟩, ⟨145, true, (280717/1000000)⟩, ⟨359, true, (380403/1000000)⟩, ⟨349, false, (391111/500000)⟩, ⟨258, true, (21139/50000)⟩, ⟨239, true, (364419/1000000)⟩, ⟨379, true, (36437/250000)⟩, ⟨568, true, (110889/500000)⟩, ⟨168, true, (122803/1000000)⟩, ⟨578, true, (118581/1000000)⟩, ⟨268, true, (54001/500000)⟩, ⟨69, true, (109663/500000)⟩, ⟨345, true, (136557/1000000)⟩, ⟨157, true, (94717/1000000)⟩, ⟨248, true, (39961/250000)⟩, ⟨189, false, (61078665071/100000000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (513546066167/1000000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265651978997/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 32, 34, 35, 41, 44, 45, 47, 50, 51, 57, 58, 61, 76, 77, 78, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 48, 49, 31, 5, 18, 57], ⟨367, true, (106063/1000000)⟩⟩, ⟨.polynomial 59, [0, 51], ⟨35, true, (705913/1000000)⟩⟩, ⟨.polynomial 60, [62, 15], ⟨249, true, (178839/250000)⟩⟩, ⟨.polynomial 61, [2, 53], ⟨135, true, (705913/1000000)⟩⟩, ⟨.polynomial 63, [73, 6, 54], ⟨56, true, (175181/500000)⟩⟩, ⟨.polynomial 64, [71, 67, 10], ⟨235, true, (172547/500000)⟩⟩, ⟨.polynomial 92, [72, 66, 5], ⟨237, true, (292063/1000000)⟩⟩, ⟨.polynomial 65, [70, 69, 24], ⟨245, true, (363263/1000000)⟩⟩]
def state88 : List Endpoint := [⟨245, true, (363263/1000000)⟩, ⟨237, true, (292063/1000000)⟩, ⟨235, true, (172547/500000)⟩, ⟨56, true, (175181/500000)⟩, ⟨135, true, (705913/1000000)⟩, ⟨249, true, (178839/250000)⟩, ⟨35, true, (705913/1000000)⟩, ⟨367, true, (106063/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 66, [71, 68, 23], ⟨247, true, (174821/500000)⟩⟩, ⟨.polynomial 100, [53, 0, 61], ⟨279, false, (108431/250000)⟩⟩, ⟨.polynomial 67, [70, 42, 14], ⟨278, true, (44709/125000)⟩⟩, ⟨.polynomial 2, [14, 39, 63], ⟨349, true, (216271/500000)⟩⟩, ⟨.polynomial 69, [70, 30, 42], ⟨138, true, (33861/100000)⟩⟩, ⟨.polynomial 70, [71, 70, 25], ⟨139, true, (201111/500000)⟩⟩, ⟨.polynomial 71, [67, 66, 25], ⟨149, true, (9743/31250)⟩⟩, ⟨.polynomial 72, [24, 67, 63], ⟨489, true, (337589/1000000)⟩⟩]
def state89 : List Endpoint := [⟨489, true, (337589/1000000)⟩, ⟨149, true, (9743/31250)⟩, ⟨139, true, (201111/500000)⟩, ⟨138, true, (33861/100000)⟩, ⟨349, true, (216271/500000)⟩, ⟨278, true, (44709/125000)⟩, ⟨279, false, (108431/250000)⟩, ⟨247, true, (174821/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 103, [51, 66, 26], ⟨156, true, (91123/250000)⟩⟩, ⟨.polynomial 73, [67, 66, 30], ⟨569, true, (150753/500000)⟩⟩, ⟨.polynomial 5, [83, 15, 45, 54, 60], ⟨234, true, (142381/1000000)⟩⟩, ⟨.polynomial 74, [17, 77, 41, 24, 39], ⟨36, true, (98349/1000000)⟩⟩, ⟨.polynomial 75, [54, 7, 79, 16, 41], ⟨358, true, (38889/250000)⟩⟩, ⟨.polynomial 101, [80, 7, 9, 8, 42], ⟨389, true, (255629/1000000)⟩⟩, ⟨.polynomial 9, [18, 79, 46, 80, 62], ⟨356, true, (31819/200000)⟩⟩, ⟨.polynomial 76, [4, 78, 15, 82, 42], ⟨248, true, (1599/10000)⟩⟩]
def state90 : List Endpoint := [⟨248, true, (1599/10000)⟩, ⟨356, true, (31819/200000)⟩, ⟨389, true, (255629/1000000)⟩, ⟨358, true, (38889/250000)⟩, ⟨36, true, (98349/1000000)⟩, ⟨234, true, (142381/1000000)⟩, ⟨569, true, (150753/500000)⟩, ⟨156, true, (91123/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 11, [88, 8, 0, 9, 68], ⟨148, true, (16347/62500)⟩⟩, ⟨.polynomial 12, [23, 86, 94, 19, 72], ⟨357, true, (141657/1000000)⟩⟩, ⟨.polynomial 78, [22, 81, 5, 49, 65], ⟨345, true, (27313/200000)⟩⟩, ⟨.polynomial 14, [97, 12, 95, 91, 70], ⟨14, true, (38169/250000)⟩⟩, ⟨.polynomial 15, [50, 79, 96, 24, 68], ⟨15, true, (60561/500000)⟩⟩, ⟨.polynomial 79, [92, 11, 91, 43, 35], ⟨269, true, (89337/500000)⟩⟩, ⟨.polynomial 95, [23, 82, 21, 58, 71], ⟨279, true, (180631/1000000)⟩⟩, ⟨.polynomial 16, [22, 79, 20, 83, 21], ⟨478, true, (151663/1000000)⟩⟩]
def state91 : List Endpoint := [⟨478, true, (151663/1000000)⟩, ⟨279, true, (180631/1000000)⟩, ⟨269, true, (89337/500000)⟩, ⟨15, true, (60561/500000)⟩, ⟨14, true, (38169/250000)⟩, ⟨345, true, (27313/200000)⟩, ⟨357, true, (141657/1000000)⟩, ⟨148, true, (16347/62500)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 21, [8, 65, 16, 40, 29, 99, 74], ⟨46, true, (166581/1000000)⟩⟩, ⟨.polynomial 81, [88, 99, 12, 96, 92, 95, 52], ⟨268, true, (10801/100000)⟩⟩, ⟨.polynomial 26, [6, 8, 87, 32, 41, 7, 54], ⟨47, true, (29519/250000)⟩⟩, ⟨.polynomial 28, [10, 92, 19, 93, 20, 53, 72], ⟨346, true, (153913/1000000)⟩⟩, ⟨.polynomial 97, [97, 20, 25, 90, 62, 88, 80], ⟨578, true, (59323/500000)⟩⟩, ⟨.polynomial 102, [96, 48, 21, 37, 15, 90, 62], ⟨178, true, (217759/1000000)⟩⟩, ⟨.polynomial 82, [34, 105, 9, 56, 60, 67, 83], ⟨168, true, (7677/62500)⟩⟩, ⟨.polynomial 36, [37, 50, 10, 67, 61, 88, 59], ⟨79, true, (136319/1000000)⟩⟩]
def state92 : List Endpoint := [⟨79, true, (136319/1000000)⟩, ⟨168, true, (7677/62500)⟩, ⟨178, true, (217759/1000000)⟩, ⟨578, true, (59323/500000)⟩, ⟨346, true, (153913/1000000)⟩, ⟨47, true, (29519/250000)⟩, ⟨268, true, (10801/100000)⟩, ⟨46, true, (166581/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨79, true, (136319/1000000)⟩, ⟨168, true, (7677/62500)⟩, ⟨178, true, (217759/1000000)⟩, ⟨578, true, (59323/500000)⟩, ⟨346, true, (153913/1000000)⟩, ⟨47, true, (29519/250000)⟩, ⟨268, true, (10801/100000)⟩, ⟨46, true, (166581/1000000)⟩, ⟨478, true, (151663/1000000)⟩, ⟨279, true, (180631/1000000)⟩, ⟨269, true, (89337/500000)⟩, ⟨15, true, (60561/500000)⟩, ⟨14, true, (38169/250000)⟩, ⟨345, true, (27313/200000)⟩, ⟨357, true, (141657/1000000)⟩, ⟨248, true, (1599/10000)⟩, ⟨356, true, (31819/200000)⟩, ⟨358, true, (38889/250000)⟩, ⟨36, true, (98349/1000000)⟩, ⟨156, true, (91123/250000)⟩, ⟨139, true, (201111/500000)⟩, ⟨138, true, (33861/100000)⟩, ⟨247, true, (174821/500000)⟩, ⟨245, true, (363263/1000000)⟩, ⟨56, true, (175181/500000)⟩, ⟨135, true, (705913/1000000)⟩, ⟨249, true, (178839/250000)⟩, ⟨37, true, (384277/1000000)⟩, ⟨26, true, (26297/200000)⟩, ⟨179, true, (7861/62500)⟩, ⟨146, true, (59919/250000)⟩, ⟨368, true, (122807/1000000)⟩, ⟨134, false, (719283/1000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨249, false, (438183/500000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 26, 27, 31, 32, 35, 36, 37, 41, 48, 51, 56, 58, 61, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 37, [25, 41, 21, 42, 17, 29, 34], ⟨379, true, (29159/200000)⟩⟩, ⟨.polynomial 40, [6, 61, 49], ⟨45, true, (76019/250000)⟩⟩, ⟨.polynomial 41, [7, 2, 47], ⟨49, true, (69479/200000)⟩⟩, ⟨.polynomial 88, [60, 13, 52], ⟨239, true, (182337/500000)⟩⟩, ⟨.polynomial 90, [8, 54, 34], ⟨134, true, (486589/1000000)⟩⟩, ⟨.polynomial 46, [19, 4, 47], ⟨359, true, (95113/250000)⟩⟩, ⟨.polynomial 48, [56, 37, 7], ⟨138, true, (338639/1000000)⟩⟩, ⟨.polynomial 50, [15, 52, 48], ⟨489, true, (337663/1000000)⟩⟩]
def state93 : List Endpoint := [⟨489, true, (337663/1000000)⟩, ⟨138, true, (338639/1000000)⟩, ⟨359, true, (95113/250000)⟩, ⟨134, true, (486589/1000000)⟩, ⟨239, true, (182337/500000)⟩, ⟨49, true, (69479/200000)⟩, ⟨45, true, (76019/250000)⟩, ⟨379, true, (29159/200000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 55, [19], ⟨13, true, (60561/500000)⟩⟩, ⟨.polynomial 56, [4], ⟨145, false, (513411/1000000)⟩⟩, ⟨.polynomial 57, [23], ⟨135, false, (172687/200000)⟩⟩, ⟨.polynomial 57, [36], ⟨345, false, (294087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 18, 70, 40, 10, 35, 59], ⟨456, true, (22159/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 19, 71, 41, 18, 35, 21], ⟨467, true, (163703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [53, 20, 72, 42, 11, 40, 6], ⟨469, true, (200633/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [54, 21, 73, 43, 15, 24, 56], ⟨679, true, (57777/500000)⟩⟩]
def state94 : List Endpoint := [⟨679, true, (57777/500000)⟩, ⟨469, true, (200633/500000)⟩, ⟨467, true, (163703/1000000)⟩, ⟨456, true, (22159/125000)⟩, ⟨345, false, (294087/1000000)⟩, ⟨135, false, (172687/200000)⟩, ⟨145, false, (513411/1000000)⟩, ⟨13, true, (60561/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 32, 40, 34, 75, 36, 60], ⟨169, true, (108461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [55, 31, 77, 44, 28, 42], ⟨157, true, (47359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 32, 78, 45, 77, 38, 62], ⟨179, true, (125893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 4, 29, 74, 80, 31, 78], ⟨16, true, (52583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [57, 65, 29, 42, 35, 12], ⟨478, true, (30337/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 40, 71, 37, 9, 11], ⟨456, false, (365527/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 5, 71, 72, 47, 16], ⟨356, true, (79551/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 25, 26, 5, 47, 3, 81], ⟨67, true, (32963/200000)⟩⟩]
def state95 : List Endpoint := [⟨67, true, (32963/200000)⟩, ⟨356, true, (79551/500000)⟩, ⟨456, false, (365527/1000000)⟩, ⟨478, true, (30337/200000)⟩, ⟨16, true, (52583/500000)⟩, ⟨179, true, (125893/1000000)⟩, ⟨157, true, (47359/500000)⟩, ⟨169, true, (108461/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨67, true, (32963/200000)⟩, ⟨356, true, (79551/500000)⟩, ⟨456, false, (365527/1000000)⟩, ⟨478, true, (30337/200000)⟩, ⟨179, true, (125893/1000000)⟩, ⟨157, true, (47359/500000)⟩, ⟨169, true, (108461/500000)⟩, ⟨679, true, (57777/500000)⟩, ⟨469, true, (200633/500000)⟩, ⟨467, true, (163703/1000000)⟩, ⟨456, true, (22159/125000)⟩, ⟨345, false, (294087/1000000)⟩, ⟨135, false, (172687/200000)⟩, ⟨13, true, (60561/500000)⟩, ⟨138, true, (338639/1000000)⟩, ⟨239, true, (182337/500000)⟩, ⟨578, true, (59323/500000)⟩, ⟨46, true, (166581/1000000)⟩, ⟨345, true, (27313/200000)⟩, ⟨248, true, (1599/10000)⟩, ⟨368, true, (122807/1000000)⟩, ⟨134, false, (719283/1000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (200119027727/250000000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨249, false, (438183/500000)⟩, ⟨35, false, (437127/500000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 27, 31, 37, 39, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [22, 29, 30, 16, 1, 20, 37], ⟨367, true, (6629/62500)⟩⟩, ⟨.polynomial 59, [0, 32], ⟨35, true, (352957/500000)⟩⟩, ⟨.polynomial 60, [42, 9], ⟨249, true, (178851/250000)⟩⟩, ⟨.polynomial 61, [2, 34], ⟨135, true, (352957/500000)⟩⟩, ⟨.polynomial 63, [52, 4, 35], ⟨56, true, (70163/200000)⟩⟩, ⟨.polynomial 64, [50, 47, 6], ⟨235, true, (172551/500000)⟩⟩, ⟨.polynomial 65, [49, 48, 16], ⟨245, true, (45409/125000)⟩⟩, ⟨.polynomial 66, [50, 47, 16], ⟨247, true, (349703/1000000)⟩⟩]
def state96 : List Endpoint := [⟨247, true, (349703/1000000)⟩, ⟨245, true, (45409/125000)⟩, ⟨235, true, (172551/500000)⟩, ⟨56, true, (70163/200000)⟩, ⟨135, true, (352957/500000)⟩, ⟨249, true, (178851/250000)⟩, ⟨35, true, (352957/500000)⟩, ⟨367, true, (6629/62500)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 70, [46, 45, 14], ⟨139, true, (201461/500000)⟩⟩, ⟨.polynomial 93, [45, 43, 14], ⟨145, true, (140359/500000)⟩⟩, ⟨.polynomial 71, [44, 43, 14], ⟨149, true, (311893/1000000)⟩⟩, ⟨.polynomial 72, [14, 44, 40], ⟨489, true, (67537/200000)⟩⟩, ⟨.polynomial 73, [43, 42, 19], ⟨569, true, (150777/500000)⟩⟩, ⟨.polynomial 5, [57, 10, 28, 32, 38], ⟨234, true, (17807/125000)⟩⟩, ⟨.polynomial 74, [12, 52, 27, 15, 26], ⟨36, true, (6147/62500)⟩⟩, ⟨.polynomial 75, [33, 29, 54, 11, 36], ⟨358, true, (77783/500000)⟩⟩]
def state97 : List Endpoint := [⟨358, true, (77783/500000)⟩, ⟨36, true, (6147/62500)⟩, ⟨234, true, (17807/125000)⟩, ⟨569, true, (150777/500000)⟩, ⟨489, true, (67537/200000)⟩, ⟨149, true, (311893/1000000)⟩, ⟨145, true, (140359/500000)⟩, ⟨139, true, (201461/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 76, [2, 51, 9, 55, 27], ⟨248, true, (159927/1000000)⟩⟩, ⟨.polynomial 94, [9, 5, 0, 50, 43], ⟨478, true, (3793/25000)⟩⟩, ⟨.polynomial 12, [16, 59, 66, 12, 46], ⟨357, true, (70829/500000)⟩⟩, ⟨.polynomial 104, [36, 61, 14, 62, 21], ⟨26, true, (131639/1000000)⟩⟩, ⟨.polynomial 79, [63, 7, 62, 28, 22], ⟨269, true, (2794/15625)⟩⟩, ⟨.polynomial 81, [56, 66, 5, 64, 60, 63, 32], ⟨268, true, (54007/500000)⟩⟩, ⟨.polynomial 37, [18, 51, 36, 52, 6, 26, 45], ⟨379, true, (145823/1000000)⟩⟩, ⟨.polynomial 105, [3, 69, 1], ⟨28, true, (332653/1000000)⟩⟩]
def state98 : List Endpoint := [⟨28, true, (332653/1000000)⟩, ⟨379, true, (145823/1000000)⟩, ⟨268, true, (54007/500000)⟩, ⟨269, true, (2794/15625)⟩, ⟨26, true, (131639/1000000)⟩, ⟨357, true, (70829/500000)⟩, ⟨478, true, (3793/25000)⟩, ⟨248, true, (159927/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨28, true, (332653/1000000)⟩, ⟨379, true, (145823/1000000)⟩, ⟨269, true, (2794/15625)⟩, ⟨357, true, (70829/500000)⟩, ⟨478, true, (3793/25000)⟩, ⟨36, true, (6147/62500)⟩, ⟨149, true, (311893/1000000)⟩, ⟨145, true, (140359/500000)⟩, ⟨139, true, (201461/500000)⟩, ⟨247, true, (349703/1000000)⟩, ⟨235, true, (172551/500000)⟩, ⟨56, true, (70163/200000)⟩, ⟨135, true, (352957/500000)⟩, ⟨249, true, (178851/250000)⟩, ⟨367, true, (6629/62500)⟩, ⟨356, true, (79551/500000)⟩, ⟨368, true, (122807/1000000)⟩, ⟨139, false, (635012591391/1000000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 3, 5, 6, 9, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 44, 48, 51, 53, 54, 55, 56, 57, 58, 61, 62, 63, 65, 69, 70, 71, 73, 74] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 87, [5, 30, 16], ⟨38, true, (314159/1000000)⟩⟩, ⟨.polynomial 88, [30, 3, 26], ⟨239, true, (22801/62500)⟩⟩, ⟨.polynomial 46, [5, 3, 22], ⟨359, true, (380481/1000000)⟩⟩, ⟨.polynomial 50, [7, 26, 22], ⟨489, true, (8443/25000)⟩⟩, ⟨.polynomial 56, [11], ⟨134, false, (359641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [23, 20, 16, 10, 36, 13, 27], ⟨169, true, (217363/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [23, 0, 31, 32, 18, 3], ⟨356, true, (79553/500000)⟩⟩]
def state99 : List Endpoint := [⟨356, true, (79553/500000)⟩, ⟨169, true, (217363/1000000)⟩, ⟨134, false, (359641/500000)⟩, ⟨489, true, (8443/25000)⟩, ⟨359, true, (380481/1000000)⟩, ⟨239, true, (22801/62500)⟩, ⟨38, true, (314159/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-314159/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-22801/62500),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-178851/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((359641/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-380481/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-352957/500000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-201461/500000),[])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-8443/25000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((359641/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-311893/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-6629/62500),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-79553/500000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-349703/1000000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-332653/1000000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]), (-1,[1]), ((-172551/500000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-70829/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (314159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((314159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (22801/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((22801/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (178851/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((178851/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (359641/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((359641/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (380481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((380481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (352957/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((352957/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (201461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((201461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (8443/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((8443/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (140359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((140359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (311893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((311893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (6629/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((6629/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (79553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((79553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (349703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((349703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (332653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((332653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (172551/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((172551/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (70829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((70829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((260483/1000000),(3489/6250)), ((38633/250000),(120033/250000)), ((316319/500000),(421043/500000)), ((235881/500000),(47459/62500)), ((316319/500000),(421043/500000)), ((650291/1000000),(8623/10000)), ((370107/1000000),(342111/500000)), ((135197/1000000),(102059/250000)), ((7818/15625),(341081/500000)), ((38787/62500),(808707/1000000)), ((836037/1000000),1), ((85209/500000),(401671/1000000)), ((33341/200000),(224047/500000)), ((441093/500000),1)]

def box0 : Box := [((30973/250000),(71813/125000)), ((61817/500000),(254719/500000)), ((606021/1000000),(872489/1000000)), ((212237/500000),(382067/500000)), ((606021/1000000),(437127/500000)), ((650291/1000000),(219027/250000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((388849/500000),1), ((72453/500000),(528219/1000000)), ((61817/500000),(493773/1000000)), ((30831/40000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(72453/500000)⟩, ⟨1,1,false,(254719/500000)⟩, ⟨2,12,false,(251419/500000)⟩, ⟨2,13,true,(30831/40000)⟩, ⟨3,2,false,(872489/1000000)⟩, ⟨3,10,true,(388849/500000)⟩, ⟨4,3,false,(382067/500000)⟩, ⟨5,12,false,(493773/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30973/250000),(71813/125000)), ((61817/500000),(254719/500000)), ((606021/1000000),(872489/1000000)), ((212237/500000),(762229/1000000)), ((308167/500000),(437127/500000)), ((650291/1000000),(871521/1000000)), ((156407/500000),(727943/1000000)), ((124189/1000000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((388849/500000),1), ((72453/500000),(85669/200000)), ((150401/1000000),(493773/1000000)), ((850681/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(308167/500000)⟩, ⟨7,12,true,(150401/1000000)⟩, ⟨8,11,false,(85669/200000)⟩, ⟨9,3,false,(762229/1000000)⟩, ⟨10,13,true,(850681/1000000)⟩, ⟨11,5,false,(871521/1000000)⟩, ⟨12,7,true,(124189/1000000)⟩, ⟨13,6,true,(156407/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((30973/250000),(71813/125000)), ((61817/500000),(254719/500000)), ((308167/500000),(872489/1000000)), ((212237/500000),(762229/1000000)), ((308167/500000),(437127/500000)), ((650291/1000000),(871521/1000000)), ((156407/500000),(71421/100000)), ((124189/1000000),(54473/125000)), ((7818/15625),(356553/500000)), ((581503/1000000),(406599/500000)), ((388849/500000),1), ((72453/500000),(85669/200000)), ((150401/1000000),(493773/1000000)), ((850681/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,false,(724483/1000000)⟩, ⟨15,6,false,(71421/100000)⟩, ⟨16,9,true,(579429/1000000)⟩, ⟨17,7,false,(54473/125000)⟩, ⟨18,9,false,(406599/500000)⟩, ⟨19,9,true,(581503/1000000)⟩, ⟨20,8,false,(356553/500000)⟩, ⟨21,2,true,(308167/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124189/1000000),(562019/1000000)), ((125209/1000000),(254719/500000)), ((308167/500000),(16987/20000)), ((106311/250000),(762229/1000000)), ((308167/500000),(16987/20000)), ((650291/1000000),(13546/15625)), ((156407/500000),(71421/100000)), ((124189/1000000),(54473/125000)), ((7818/15625),(356553/500000)), ((581503/1000000),(406599/500000)), ((388849/500000),1), ((72453/500000),(85669/200000)), ((150401/1000000),(493773/1000000)), ((850681/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(872489/1000000)⟩, ⟨22,0,true,(124189/1000000)⟩, ⟨23,2,false,(16987/20000)⟩, ⟨24,4,false,(16987/20000)⟩, ⟨25,5,false,(13546/15625)⟩, ⟨26,1,true,(125209/1000000)⟩, ⟨27,3,true,(106311/250000)⟩, ⟨28,0,false,(562019/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((116639/500000),(562019/1000000)), ((29353/200000),(242267/500000)), ((308167/500000),(845609/1000000)), ((106311/250000),(762229/1000000)), ((308167/500000),(16987/20000)), ((650291/1000000),(13546/15625)), ((156407/500000),(71421/100000)), ((124189/1000000),(54473/125000)), ((7818/15625),(356553/500000)), ((581503/1000000),(406599/500000)), ((388849/500000),1), ((79933/500000),(85669/200000)), ((150401/1000000),(58861/125000)), ((850681/1000000),1)]
def cutGroup4 : List Cut := [⟨29,0,true,(32107/250000)⟩, ⟨30,0,true,(116639/500000)⟩, ⟨31,1,true,(29353/200000)⟩, ⟨0,11,true,(79933/500000)⟩, ⟨32,1,false,(63031/125000)⟩, ⟨1,1,false,(242267/500000)⟩, ⟨2,12,false,(58861/125000)⟩, ⟨3,2,false,(845609/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((116639/500000),(562019/1000000)), ((29353/200000),(242267/500000)), ((308167/500000),(845609/1000000)), ((1386/3125),(47479/62500)), ((630789/1000000),(16987/20000)), ((650291/1000000),(13546/15625)), ((156407/500000),(71421/100000)), ((124189/1000000),(54473/125000)), ((7818/15625),(356553/500000)), ((581503/1000000),(406599/500000)), ((204703/250000),1), ((79933/500000),(40943/100000)), ((20607/125000),(468869/1000000)), ((173047/200000),1)]
def cutGroup5 : List Cut := [⟨3,10,true,(204703/250000)⟩, ⟨5,12,false,(468869/1000000)⟩, ⟨6,4,true,(630789/1000000)⟩, ⟨7,12,true,(20607/125000)⟩, ⟨8,3,true,(1386/3125)⟩, ⟨8,11,false,(40943/100000)⟩, ⟨9,3,false,(47479/62500)⟩, ⟨10,13,true,(173047/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((116639/500000),(562019/1000000)), ((29353/200000),(242267/500000)), ((308167/500000),(845609/1000000)), ((1386/3125),(47479/62500)), ((630789/1000000),(16987/20000)), ((650291/1000000),(432067/500000)), ((173159/500000),(344067/500000)), ((33269/250000),(54473/125000)), ((7818/15625),(353497/500000)), ((119421/200000),(406599/500000)), ((204703/250000),1), ((79933/500000),(40943/100000)), ((20607/125000),(468869/1000000)), ((173047/200000),1)]
def cutGroup6 : List Cut := [⟨11,5,false,(432067/500000)⟩, ⟨12,7,true,(33269/250000)⟩, ⟨13,6,true,(173159/500000)⟩, ⟨14,6,false,(346749/500000)⟩, ⟨33,8,false,(177123/250000)⟩, ⟨15,6,false,(344067/500000)⟩, ⟨34,8,false,(353497/500000)⟩, ⟨16,9,true,(119421/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((116639/500000),(562019/1000000)), ((29353/200000),(242267/500000)), ((630789/1000000),(211237/250000)), ((1386/3125),(47479/62500)), ((630789/1000000),(211237/250000)), ((650291/1000000),(431627/500000)), ((173159/500000),(344067/500000)), ((33269/250000),(16647/40000)), ((7818/15625),(27491/40000)), ((119421/200000),(25333/31250)), ((204703/250000),1), ((79933/500000),(40943/100000)), ((20607/125000),(468869/1000000)), ((173047/200000),1)]
def cutGroup7 : List Cut := [⟨17,7,false,(16647/40000)⟩, ⟨18,9,false,(25333/31250)⟩, ⟨20,8,false,(27491/40000)⟩, ⟨21,2,true,(630789/1000000)⟩, ⟨21,4,false,(845609/1000000)⟩, ⟨23,2,false,(211237/250000)⟩, ⟨24,4,false,(211237/250000)⟩, ⟨25,5,false,(431627/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((260483/1000000),(559737/1000000)), ((154287/1000000),(120033/250000)), ((630789/1000000),(210543/250000)), ((1386/3125),(47479/62500)), ((630789/1000000),(211237/250000)), ((650291/1000000),(431627/500000)), ((173159/500000),(344067/500000)), ((33269/250000),(16647/40000)), ((7818/15625),(27491/40000)), ((119421/200000),(25333/31250)), ((204703/250000),1), ((85209/500000),(40943/100000)), ((20607/125000),(224047/500000)), ((173047/200000),1)]
def cutGroup8 : List Cut := [⟨26,1,true,(18453/125000)⟩, ⟨28,0,false,(559737/1000000)⟩, ⟨30,0,true,(260483/1000000)⟩, ⟨31,1,true,(154287/1000000)⟩, ⟨0,11,true,(85209/500000)⟩, ⟨1,1,false,(120033/250000)⟩, ⟨2,12,false,(224047/500000)⟩, ⟨3,2,false,(210543/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((260483/1000000),(559737/1000000)), ((154287/1000000),(120033/250000)), ((630789/1000000),(210543/250000)), ((235881/500000),(47459/62500)), ((316319/500000),(211237/250000)), ((650291/1000000),(431441/500000)), ((173159/500000),(344067/500000)), ((33269/250000),(16647/40000)), ((7818/15625),(27491/40000)), ((119421/200000),(25333/31250)), ((836037/1000000),1), ((85209/500000),(401671/1000000)), ((33341/200000),(224047/500000)), ((441093/500000),1)]
def cutGroup9 : List Cut := [⟨3,10,true,(836037/1000000)⟩, ⟨6,4,true,(316319/500000)⟩, ⟨7,12,true,(33341/200000)⟩, ⟨8,3,true,(235881/500000)⟩, ⟨8,11,false,(401671/1000000)⟩, ⟨9,3,false,(47459/62500)⟩, ⟨10,13,true,(441093/500000)⟩, ⟨11,5,false,(431441/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((260483/1000000),(559737/1000000)), ((154287/1000000),(120033/250000)), ((630789/1000000),(210543/250000)), ((235881/500000),(47459/62500)), ((316319/500000),(211237/250000)), ((650291/1000000),(431441/500000)), ((370107/1000000),(342111/500000)), ((135197/1000000),(102059/250000)), ((7818/15625),(341081/500000)), ((38787/62500),(808707/1000000)), ((836037/1000000),1), ((85209/500000),(401671/1000000)), ((33341/200000),(224047/500000)), ((441093/500000),1)]
def cutGroup10 : List Cut := [⟨12,7,true,(135197/1000000)⟩, ⟨13,6,true,(370107/1000000)⟩, ⟨14,6,false,(342751/500000)⟩, ⟨15,6,false,(342111/500000)⟩, ⟨16,9,true,(38787/62500)⟩, ⟨17,7,false,(102059/250000)⟩, ⟨18,9,false,(808707/1000000)⟩, ⟨20,8,false,(341081/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,2,true,(316319/500000)⟩, ⟨21,4,false,(210543/250000)⟩, ⟨23,2,false,(421043/500000)⟩, ⟨24,4,false,(421043/500000)⟩, ⟨25,5,false,(8623/10000)⟩, ⟨26,1,true,(38633/250000)⟩, ⟨28,0,false,(3489/6250)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  exact coordinate_bounds p hbox hs hstate99


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,2) false, Bracket.fact (3,7,9) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9961335783/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((69557163147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((2338547089/31250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-72450549521/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-8154261957/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-24927134547/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3876187573/31250000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((3745268937/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-77778740541/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13972220363/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-41165812607/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-19392761987/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2175414061/1000000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((87744989/7812500000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1597566833/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((343777/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨159, false, (236186814129/1000000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨145, false, (250022885747/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨138, false, (285444295349/500000000000)⟩, ⟨359, false, (675381/1000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨259, false, (675381/1000000)⟩, ⟨125, false, (3961224671/5000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨247, false, (130147788759/250000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨235, false, (343777/500000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨48, false, (294463/500000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨39, false, (92432222733/125000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (203266852101/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3285968477/25000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (21680778897/125000000000)⟩, ⟨134, true, (249977114253/500000000000)⟩, ⟨345, true, (78957/500000)⟩, ⟨289, true, (159717130107/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (77778740541/250000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (296931677147/1000000000000)⟩, ⟨69, true, (72450549521/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (234189602071/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (9961335783/31250000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197073062001/500000000000)⟩, ⟨29, true, (139496826511/1000000000000)⟩, ⟨27, true, (46495388501/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (73283091607/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (282368606031/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((282368606031/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (289444200369/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((289444200369/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (236186814129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((236186814129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (376901667539/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((376901667539/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (265103885449/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((265103885449/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (302349403617/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((302349403617/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (214853386863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((214853386863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (250022885747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((250022885747/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (554513774043/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((554513774043/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (8755591771/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((8755591771/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (73234568541/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((73234568541/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (285444295349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((285444295349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (675381/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((675381/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (183681/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((183681/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (421043/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((421043/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (45072839247/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((45072839247/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (54087258303/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((54087258303/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (198769400659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((198769400659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (421696750843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((421696750843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (229648988471/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((229648988471/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (675381/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((675381/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (3961224671/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((3961224671/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (419862620587/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((419862620587/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (130147788759/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((130147788759/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (154978939307/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((154978939307/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (343777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((343777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (81535947559/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((81535947559/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (140859146861/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((140859146861/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (294463/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((294463/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (302926937999/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((302926937999/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (92432222733/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((92432222733/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (229594250489/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((229594250489/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (421043/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((421043/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (22737089467/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((22737089467/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (133511269823/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((133511269823/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2131841253/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2131841253/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (10231194777/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((10231194777/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (203266852101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-203266852101/500000000000))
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
    floor_seed hs (4,5,6) true (3285968477/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3285968477/25000000000))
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
    floor_seed hs (3,4,7) true (21680778897/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-21680778897/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (249977114253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-249977114253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (78957/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-78957/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (159717130107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-159717130107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (77778740541/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-77778740541/250000000000))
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
    floor_seed hs (2,4,1) true (141143378543/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-141143378543/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (296931677147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-296931677147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (72450549521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-72450549521/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (234189602071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-234189602071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (9961335783/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9961335783/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (197073062001/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-197073062001/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (139496826511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-139496826511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (46495388501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-46495388501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (73283091607/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-73283091607/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(-1,[49, 789]), (1,[79, 489]), (-1,[89, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 4 7 3 1 8 9
def clause : Clause := [[(-1,[138, 479]), (1,[189, 347]), (-1,[389, 147]), (-1,[139, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(-1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C153

namespace C154
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 1 6 3 4 8 9
def clause : Clause := [[(-1,[348, 169]), (-1,[489, 136]), (1,[389, 146]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (1,[146, 79]), (-1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (1,[146, 89]), (-1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.affine (2,4,8,9)
def clause : Clause := [[(1,[248]), (-1,[289]), (1,[249]), (-1,[489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(1,[346]), (-1,[369]), (-1,[349]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(1,[468]), (-1,[489]), (1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(1,[134, 169]), (-1,[136, 149]), (-1,[139, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨6,2,5,7,9⟩
def clause : Clause := [[(-1,[256, 679]), (1,[267, 569]), (-1,[269, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(1,[346, 167]), (-1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (-1,[136, 468]), (1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(-1,[156, 679]), (-1,[567, 169]), (1,[569, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [[(1,[48, 168]), (-1,[18, 468]), (-1,[68, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨9,2,3,4,8⟩
def clause : Clause := [[(-1,[239, 489]), (-1,[249, 389]), (1,[289, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨9,2,4,1,6⟩
def clause : Clause := [[(-1,[249, 169]), (1,[129, 469]), (1,[269, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨9,2,4,6,8⟩
def clause : Clause := [[(-1,[249, 689]), (-1,[269, 489]), (1,[289, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (-1,[279, 689]), (1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨9,4,1,6,8⟩
def clause : Clause := [[(-1,[149, 689]), (1,[469, 189]), (-1,[489, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨9,4,6,7,8⟩
def clause : Clause := [[(-1,[469, 789]), (-1,[479, 689]), (1,[489, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 0 7 4 5 6 8
def clause : Clause := [[(1,[456, 78]), (-1,[568, 47]), (-1,[468, 57]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (1,[146, 38]), (-1,[136, 48]), (-1,[346, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 4 5 6 7 9
def clause : Clause := [[(-1,[567, 249]), (-1,[679, 245]), (-1,[579, 246]), (1,[569, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 2 6 4 7 8 9
def clause : Clause := [[(1,[478, 269]), (-1,[789, 246]), (-1,[489, 267]), (-1,[479, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 2 7 4 6 8 9
def clause : Clause := [[(-1,[468, 279]), (-1,[689, 247]), (-1,[489, 267]), (1,[469, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 5 1 3 4 8 9
def clause : Clause := [[(-1,[348, 159]), (-1,[489, 135]), (-1,[389, 145]), (1,[349, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(1,[347, 569]), (-1,[479, 356]), (-1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 5 6 4 7 8 9
def clause : Clause := [[(1,[478, 569]), (-1,[789, 456]), (-1,[489, 567]), (-1,[479, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 5 6 1 7 8 9
def clause : Clause := [[(1,[178, 569]), (-1,[789, 156]), (-1,[189, 567]), (-1,[179, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 1 6 2 4 8 9
def clause : Clause := [[(-1,[248, 169]), (-1,[489, 126]), (1,[289, 146]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 1 6 2 7 8 9
def clause : Clause := [[(-1,[278, 169]), (-1,[789, 126]), (1,[289, 167]), (-1,[279, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 1 6 3 4 7 8
def clause : Clause := [[(-1,[347, 168]), (-1,[478, 136]), (1,[378, 146]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 6 9 2 4 7 8
def clause : Clause := [[(-1,[247, 689]), (-1,[478, 269]), (1,[278, 469]), (-1,[248, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(-1,[24, 789]), (1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C219

namespace C220
def rel : Relation := Relation.affine (0,2,4,8)
def clause : Clause := [[(1,[24]), (-1,[48]), (-1,[28]), (1,[248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C220

namespace C221
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(1,[26]), (1,[69]), (-1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C221

namespace C222
def rel : Relation := Relation.affine (0,3,4,9)
def clause : Clause := [[(1,[34]), (1,[49]), (-1,[39]), (-1,[349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C222

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause, C220.clause, C221.clause, C222.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel true (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel false (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel false (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel false (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel true (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel true (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel false (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel true (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel true (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel true (by decide) (by decide +kernel)),
    (by rw [← C220.index_eq]; exact equation_clause hs C220.rel true (by decide) (by decide +kernel)),
    (by rw [← C221.index_eq]; exact equation_clause hs C221.rel true (by decide) (by decide +kernel)),
    (by rw [← C222.index_eq]; exact equation_clause hs C222.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [102, 91, 73], ⟨25, true, (371981/1000000)⟩⟩, ⟨.polynomial 1, [99, 85, 55], ⟨39, true, (330901/1000000)⟩⟩, ⟨.polynomial 2, [79, 76, 53], ⟨245, true, (158719/500000)⟩⟩, ⟨.polynomial 3, [76, 73, 46], ⟨125, true, (248557/500000)⟩⟩, ⟨.polynomial 4, [68, 57, 49], ⟨349, true, (179723/500000)⟩⟩, ⟨.polynomial 5, [110, 98, 108, 104, 40], ⟨13, true, (13411/125000)⟩⟩, ⟨.polynomial 6, [105, 92, 0, 95, 36], ⟨15, true, (12597/125000)⟩⟩, ⟨.polynomial 7, [111, 81, 6, 84, 31], ⟨26, true, (4989/50000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (4989/50000)⟩, ⟨15, true, (12597/125000)⟩, ⟨13, true, (13411/125000)⟩, ⟨349, true, (179723/500000)⟩, ⟨125, true, (248557/500000)⟩, ⟨245, true, (158719/500000)⟩, ⟨39, true, (330901/1000000)⟩, ⟨25, true, (371981/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [107, 71, 104, 74, 41], ⟨358, true, (7463/50000)⟩⟩, ⟨.polynomial 9, [105, 4, 7, 72, 42], ⟨389, true, (5629/31250)⟩⟩, ⟨.polynomial 10, [90, 73, 89, 74, 19], ⟨234, true, (7509/62500)⟩⟩, ⟨.polynomial 11, [76, 65, 6, 71, 21], ⟨346, true, (68209/500000)⟩⟩, ⟨.polynomial 12, [74, 66, 73, 72, 22], ⟨356, true, (3089/20000)⟩⟩, ⟨.polynomial 13, [2, 57, 88, 76, 28], ⟨248, true, (135977/1000000)⟩⟩, ⟨.polynomial 14, [92, 58, 0, 60, 36], ⟨148, true, (116379/500000)⟩⟩, ⟨.polynomial 15, [80, 60, 10, 62, 21], ⟨347, true, (185997/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (185997/1000000)⟩, ⟨148, true, (116379/500000)⟩, ⟨248, true, (135977/1000000)⟩, ⟨356, true, (3089/20000)⟩, ⟨346, true, (68209/500000)⟩, ⟨234, true, (7509/62500)⟩, ⟨389, true, (5629/31250)⟩, ⟨358, true, (7463/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [115, 89, 107, 98, 51], ⟨357, true, (26529/200000)⟩⟩, ⟨.polynomial 17, [108, 89, 107, 90, 52], ⟨578, true, (101887/1000000)⟩⟩, ⟨.polynomial 18, [117, 59, 11, 79, 32], ⟨59, true, (55017/500000)⟩⟩, ⟨.polynomial 19, [122, 65, 105, 97, 38], ⟨14, true, (170809/1000000)⟩⟩, ⟨.polynomial 20, [14, 61, 106, 82, 30], ⟨15, true, (127193/1000000)⟩⟩, ⟨.polynomial 21, [117, 65, 104, 84, 29], ⟨48, true, (5943/31250)⟩⟩, ⟨.polynomial 22, [116, 59, 105, 67, 26], ⟨79, true, (5051/50000)⟩⟩, ⟨.polynomial 23, [98, 60, 90, 68, 27], ⟨279, true, (177759/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (177759/1000000)⟩, ⟨79, true, (5051/50000)⟩, ⟨48, true, (5943/31250)⟩, ⟨15, true, (127193/1000000)⟩, ⟨14, true, (170809/1000000)⟩, ⟨59, true, (55017/500000)⟩, ⟨578, true, (101887/1000000)⟩, ⟨357, true, (26529/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 109, 9, 122, 87, 112, 35], ⟨46, true, (134511/1000000)⟩⟩, ⟨.polynomial 25, [88, 2, 69, 122, 15, 120, 40], ⟨78, true, (159577/1000000)⟩⟩, ⟨.polynomial 26, [23, 111, 100, 4, 103, 116, 60], ⟨456, true, (169961/1000000)⟩⟩, ⟨.polynomial 27, [104, 1, 96, 5, 103, 112, 61], ⟨467, true, (27373/250000)⟩⟩, ⟨.polynomial 28, [120, 14, 113, 25, 118, 105, 64], ⟨568, true, (84773/500000)⟩⟩, ⟨.polynomial 29, [114, 104, 112, 106, 113, 15, 65], ⟨689, true, (170831/1000000)⟩⟩, ⟨.polynomial 30, [90, 103, 86, 26, 89, 104, 55], ⟨167, true, (58779/500000)⟩⟩, ⟨.polynomial 31, [91, 102, 85, 27, 88, 105, 56], ⟨169, true, (35679/250000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (35679/250000)⟩, ⟨167, true, (58779/500000)⟩, ⟨689, true, (170831/1000000)⟩, ⟨568, true, (84773/500000)⟩, ⟨467, true, (27373/250000)⟩, ⟨456, true, (169961/1000000)⟩, ⟨78, true, (159577/1000000)⟩, ⟨46, true, (134511/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨169, true, (35679/250000)⟩, ⟨167, true, (58779/500000)⟩, ⟨689, true, (170831/1000000)⟩, ⟨568, true, (84773/500000)⟩, ⟨467, true, (27373/250000)⟩, ⟨456, true, (169961/1000000)⟩, ⟨46, true, (134511/1000000)⟩, ⟨279, true, (177759/1000000)⟩, ⟨15, true, (127193/1000000)⟩, ⟨14, true, (170809/1000000)⟩, ⟨59, true, (55017/500000)⟩, ⟨578, true, (101887/1000000)⟩, ⟨357, true, (26529/200000)⟩, ⟨347, true, (185997/1000000)⟩, ⟨148, true, (116379/500000)⟩, ⟨356, true, (3089/20000)⟩, ⟨346, true, (68209/500000)⟩, ⟨358, true, (7463/50000)⟩, ⟨26, true, (4989/50000)⟩, ⟨13, true, (13411/125000)⟩, ⟨245, true, (158719/500000)⟩, ⟨25, true, (371981/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨159, false, (236186814129/1000000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨145, false, (250022885747/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨359, false, (675381/1000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨259, false, (675381/1000000)⟩, ⟨125, false, (3961224671/5000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨247, false, (130147788759/250000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨48, false, (294463/500000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (203266852101/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249977114253/500000000000)⟩, ⟨345, true, (78957/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (77778740541/250000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (296931677147/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (234189602071/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (9961335783/31250000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197073062001/500000000000)⟩, ⟨29, true, (139496826511/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 90, 92, 94, 95, 97, 98, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 117, 118, 119, 122, 123, 124, 128, 129, 130, 131, 132, 133, 135, 137] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [56, 20, 63, 83, 64, 82, 41], ⟨478, true, (120547/1000000)⟩⟩, ⟨.polynomial 33, [10, 13, 67, 102, 95, 79, 36], ⟨47, true, (120991/1000000)⟩⟩, ⟨.polynomial 34, [23, 68, 85, 11, 98, 89, 31], ⟨27, true, (4119/20000)⟩⟩, ⟨.polynomial 35, [99, 68, 61, 12, 13, 69, 32], ⟨79, true, (104121/1000000)⟩⟩, ⟨.polynomial 36, [78, 67, 4, 80, 75, 18, 36], ⟨468, true, (6493/62500)⟩⟩, ⟨.polynomial 37, [92, 97, 14, 84, 109, 0, 60], ⟨168, true, (149/1250)⟩⟩, ⟨.polynomial 38, [108, 62, 82, 2, 104, 70, 54], ⟨379, true, (122741/1000000)⟩⟩, ⟨.polynomial 39, [108, 64, 15, 0, 26, 65, 42], ⟨79, true, (107033/1000000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (107033/1000000)⟩, ⟨379, true, (122741/1000000)⟩, ⟨168, true, (149/1250)⟩, ⟨468, true, (6493/62500)⟩, ⟨79, true, (104121/1000000)⟩, ⟨27, true, (4119/20000)⟩, ⟨47, true, (120991/1000000)⟩, ⟨478, true, (120547/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 64, 81, 66, 25, 65, 33], ⟨379, true, (69229/500000)⟩⟩, ⟨.polynomial 41, [106, 65, 68, 100, 105, 11, 32], ⟨67, true, (119969/1000000)⟩⟩, ⟨.polynomial 42, [7, 106, 93], ⟨25, true, (7839/20000)⟩⟩, ⟨.polynomial 43, [9, 107, 80], ⟨45, true, (306991/1000000)⟩⟩, ⟨.polynomial 44, [10, 4, 76], ⟨49, true, (5016/15625)⟩⟩, ⟨.polynomial 45, [109, 3, 72], ⟨56, true, (305969/1000000)⟩⟩, ⟨.polynomial 46, [104, 98, 29], ⟨235, true, (6809/20000)⟩⟩, ⟨.polynomial 47, [101, 99, 20], ⟨245, true, (355961/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (355961/1000000)⟩, ⟨235, true, (6809/20000)⟩, ⟨56, true, (305969/1000000)⟩, ⟨49, true, (5016/15625)⟩, ⟨45, true, (306991/1000000)⟩, ⟨25, true, (7839/20000)⟩, ⟨67, true, (119969/1000000)⟩, ⟨379, true, (69229/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [102, 96, 20], ⟨247, true, (73873/250000)⟩⟩, ⟨.polynomial 49, [101, 96, 20], ⟨258, true, (177773/500000)⟩⟩, ⟨.polynomial 50, [101, 25, 76], ⟨259, true, (363759/1000000)⟩⟩, ⟨.polynomial 51, [32, 10, 83], ⟨349, true, (83491/200000)⟩⟩, ⟨.polynomial 52, [32, 11, 78], ⟨359, true, (364103/1000000)⟩⟩, ⟨.polynomial 53, [95, 93, 15], ⟨138, true, (763/2500)⟩⟩, ⟨.polynomial 54, [96, 93, 22], ⟨139, true, (82179/250000)⟩⟩, ⟨.polynomial 55, [22, 87, 79], ⟨489, true, (306547/1000000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (306547/1000000)⟩, ⟨139, true, (82179/250000)⟩, ⟨138, true, (763/2500)⟩, ⟨359, true, (364103/1000000)⟩, ⟨349, true, (83491/200000)⟩, ⟨259, true, (363759/1000000)⟩, ⟨258, true, (177773/500000)⟩, ⟨247, true, (73873/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [86, 83, 25], ⟨156, true, (151779/500000)⟩⟩, ⟨.polynomial 57, [36, 83, 81], ⟨589, true, (287887/1000000)⟩⟩, ⟨.polynomial 58, [7, 80], ⟨59, true, (24237/200000)⟩⟩, ⟨.polynomial 59, [116, 71], ⟨234, true, (6851/50000)⟩⟩, ⟨.polynomial 60, [36], ⟨13, true, (127193/1000000)⟩⟩, ⟨.polynomial 61, [99], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 62, [105], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 117, 37, 49, 129, 119, 107], ⟨368, true, (119417/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (119417/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (127193/1000000)⟩, ⟨234, true, (6851/50000)⟩, ⟨59, true, (24237/200000)⟩, ⟨589, true, (287887/1000000)⟩, ⟨156, true, (151779/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨368, true, (119417/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (127193/1000000)⟩, ⟨234, true, (6851/50000)⟩, ⟨59, true, (24237/200000)⟩, ⟨589, true, (287887/1000000)⟩, ⟨156, true, (151779/500000)⟩, ⟨489, true, (306547/1000000)⟩, ⟨139, true, (82179/250000)⟩, ⟨138, true, (763/2500)⟩, ⟨359, true, (364103/1000000)⟩, ⟨349, true, (83491/200000)⟩, ⟨258, true, (177773/500000)⟩, ⟨247, true, (73873/250000)⟩, ⟨245, true, (355961/1000000)⟩, ⟨235, true, (6809/20000)⟩, ⟨56, true, (305969/1000000)⟩, ⟨49, true, (5016/15625)⟩, ⟨45, true, (306991/1000000)⟩, ⟨25, true, (7839/20000)⟩, ⟨379, true, (69229/500000)⟩, ⟨79, true, (107033/1000000)⟩, ⟨168, true, (149/1250)⟩, ⟨27, true, (4119/20000)⟩, ⟨47, true, (120991/1000000)⟩, ⟨478, true, (120547/1000000)⟩, ⟨46, true, (134511/1000000)⟩, ⟨279, true, (177759/1000000)⟩, ⟨15, true, (127193/1000000)⟩, ⟨14, true, (170809/1000000)⟩, ⟨148, true, (116379/500000)⟩, ⟨356, true, (3089/20000)⟩, ⟨346, true, (68209/500000)⟩, ⟨358, true, (7463/50000)⟩, ⟨26, true, (4989/50000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨159, false, (236186814129/1000000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨145, false, (250022885747/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨359, false, (675381/1000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨125, false, (3961224671/5000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (203266852101/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (249977114253/500000000000)⟩, ⟨345, true, (78957/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (77778740541/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (296931677147/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (234189602071/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨37, true, (9961335783/31250000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (139496826511/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 30, 31, 38, 39, 40, 41, 46, 47, 48, 49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 103, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 127, 128, 131, 132, 133, 135, 136, 137] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 87, 98, 24, 101, 16], ⟨357, true, (70511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 88, 99, 25, 98, 14], ⟨578, true, (56161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 86, 97, 37, 21, 17, 78], ⟨456, true, (176057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 87, 98, 38, 33, 94, 34], ⟨146, true, (125477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 88, 99, 39, 29, 18, 30], ⟨467, true, (151089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [69, 89, 100, 40, 23, 94, 13], ⟨469, true, (18827/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [70, 90, 101, 41, 28, 34, 73], ⟨679, true, (110203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 39, 24, 107, 103, 16, 77], ⟨169, true, (89323/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (89323/500000)⟩, ⟨679, true, (110203/1000000)⟩, ⟨469, true, (18827/50000)⟩, ⟨467, true, (151089/1000000)⟩, ⟨146, true, (125477/500000)⟩, ⟨456, true, (176057/1000000)⟩, ⟨578, true, (56161/500000)⟩, ⟨357, true, (70511/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 7, 106, 107, 37, 88], ⟨157, true, (48973/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 86, 107, 34, 105, 82, 79], ⟨179, true, (121551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 7, 98, 100, 113, 40, 39], ⟨16, true, (54901/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 2, 97, 98, 15, 94, 93], ⟨347, true, (187829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 8, 91, 45, 13, 55], ⟨456, false, (184003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [15, 9, 92, 46, 57, 21, 49], ⟨689, false, (89759/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 86, 35, 2, 17, 44, 110], ⟨17, true, (28087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [64, 22, 94, 47, 119, 35, 118], ⟨26, true, (1969/15625)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (1969/15625)⟩, ⟨17, true, (28087/250000)⟩, ⟨689, false, (89759/200000)⟩, ⟨456, false, (184003/500000)⟩, ⟨347, true, (187829/1000000)⟩, ⟨16, true, (54901/500000)⟩, ⟨179, true, (121551/1000000)⟩, ⟨157, true, (48973/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [65, 23, 95, 48, 117, 19], ⟨36, true, (49987/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [64, 85, 38, 16, 98, 93, 25], ⟨478, true, (137589/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [64, 10, 96, 97, 80, 47, 23], ⟨56, false, (13383/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [65, 11, 97, 98, 101, 31], ⟨346, true, (72813/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [66, 12, 98, 99, 100, 31], ⟨356, true, (167959/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [67, 13, 99, 100, 23, 94], ⟨146, false, (89563/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [68, 14, 100, 101, 103, 53, 30], ⟨468, true, (74541/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [69, 15, 101, 102, 72, 93], ⟨156, false, (34999/62500)⟩⟩]
def state10 : List Endpoint := [⟨156, false, (34999/62500)⟩, ⟨468, true, (74541/500000)⟩, ⟨146, false, (89563/200000)⟩, ⟨356, true, (167959/1000000)⟩, ⟨346, true, (72813/500000)⟩, ⟨56, false, (13383/25000)⟩, ⟨478, true, (137589/1000000)⟩, ⟨36, true, (49987/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [70, 16, 102, 103, 58, 95, 30], ⟨568, true, (212103/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [71, 17, 103, 104, 72, 63], ⟨569, false, (249229/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 17, 100, 103, 53, 43, 15], ⟨67, true, (1209/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 18, 101, 104, 4, 2, 50], ⟨678, true, (142331/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [70, 18, 100, 102, 30, 74], ⟨137, false, (535713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [69, 96, 101, 11, 25, 52, 21], ⟨167, true, (19717/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 0, 99, 21, 113, 112, 10], ⟨347, true, (51983/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 1, 100, 22, 111, 10], ⟨357, true, (72317/500000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (72317/500000)⟩, ⟨347, true, (51983/250000)⟩, ⟨167, true, (19717/125000)⟩, ⟨137, false, (535713/1000000)⟩, ⟨678, true, (142331/1000000)⟩, ⟨67, true, (1209/8000)⟩, ⟨569, false, (249229/500000)⟩, ⟨568, true, (212103/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨357, true, (72317/500000)⟩, ⟨347, true, (51983/250000)⟩, ⟨167, true, (19717/125000)⟩, ⟨137, false, (535713/1000000)⟩, ⟨678, true, (142331/1000000)⟩, ⟨67, true, (1209/8000)⟩, ⟨569, false, (249229/500000)⟩, ⟨156, false, (34999/62500)⟩, ⟨468, true, (74541/500000)⟩, ⟨146, false, (89563/200000)⟩, ⟨356, true, (167959/1000000)⟩, ⟨56, false, (13383/25000)⟩, ⟨36, true, (49987/500000)⟩, ⟨26, true, (1969/15625)⟩, ⟨17, true, (28087/250000)⟩, ⟨689, false, (89759/200000)⟩, ⟨456, false, (184003/500000)⟩, ⟨16, true, (54901/500000)⟩, ⟨179, true, (121551/1000000)⟩, ⟨157, true, (48973/500000)⟩, ⟨169, true, (89323/500000)⟩, ⟨679, true, (110203/1000000)⟩, ⟨469, true, (18827/50000)⟩, ⟨467, true, (151089/1000000)⟩, ⟨146, true, (125477/500000)⟩, ⟨456, true, (176057/1000000)⟩, ⟨578, true, (56161/500000)⟩, ⟨368, true, (119417/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (127193/1000000)⟩, ⟨234, true, (6851/50000)⟩, ⟨489, true, (306547/1000000)⟩, ⟨139, true, (82179/250000)⟩, ⟨138, true, (763/2500)⟩, ⟨25, true, (7839/20000)⟩, ⟨379, true, (69229/500000)⟩, ⟨168, true, (149/1250)⟩, ⟨15, true, (127193/1000000)⟩, ⟨358, true, (7463/50000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨145, false, (250022885747/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (296931677147/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (234189602071/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (139496826511/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 40, 41, 42, 52, 53, 55, 61, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 134, 135, 136] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [7, 2, 70, 19, 39, 34, 27], ⟨378, true, (158677/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [7, 22, 70, 71, 76, 9, 33], ⟨478, true, (71653/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 70, 71, 28, 81, 36, 35], ⟨137, true, (5816/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 71, 72, 29, 13, 30, 80], ⟨367, true, (54643/500000)⟩⟩, ⟨.polynomial 63, [0, 74], ⟨35, true, (44321/62500)⟩⟩, ⟨.polynomial 64, [88, 26], ⟨249, true, (710053/1000000)⟩⟩, ⟨.polynomial 65, [2, 76], ⟨135, true, (44321/62500)⟩⟩, ⟨.polynomial 66, [19, 98, 34], ⟨38, true, (312391/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (312391/1000000)⟩, ⟨135, true, (44321/62500)⟩, ⟨249, true, (710053/1000000)⟩, ⟨35, true, (44321/62500)⟩, ⟨367, true, (54643/500000)⟩, ⟨137, true, (5816/15625)⟩, ⟨478, true, (71653/500000)⟩, ⟨378, true, (158677/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [102, 13, 78], ⟨56, true, (2697/8000)⟩⟩, ⟨.polynomial 68, [98, 94, 19], ⟨235, true, (353959/1000000)⟩⟩, ⟨.polynomial 2, [96, 95, 35], ⟨245, true, (362057/1000000)⟩⟩, ⟨.polynomial 69, [97, 94, 34], ⟨247, true, (337089/1000000)⟩⟩, ⟨.polynomial 70, [69, 0, 84], ⟨279, false, (409637/1000000)⟩⟩, ⟨.polynomial 71, [96, 95, 17], ⟨278, true, (328331/1000000)⟩⟩, ⟨.polynomial 4, [15, 50, 86], ⟨349, true, (43939/100000)⟩⟩, ⟨.polynomial 72, [15, 51, 84], ⟨359, true, (94023/250000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (94023/250000)⟩, ⟨349, true, (43939/100000)⟩, ⟨278, true, (328331/1000000)⟩, ⟨279, false, (409637/1000000)⟩, ⟨247, true, (337089/1000000)⟩, ⟨245, true, (362057/1000000)⟩, ⟨235, true, (353959/1000000)⟩, ⟨56, true, (2697/8000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [94, 43, 53], ⟨138, true, (331617/1000000)⟩⟩, ⟨.polynomial 74, [95, 94, 37], ⟨139, true, (182323/500000)⟩⟩, ⟨.polynomial 75, [94, 91, 37], ⟨145, true, (141973/500000)⟩⟩, ⟨.polynomial 76, [92, 91, 37], ⟨149, true, (307551/1000000)⟩⟩, ⟨.polynomial 77, [18, 92, 88], ⟨489, true, (164653/500000)⟩⟩, ⟨.polynomial 78, [91, 90, 42], ⟨569, true, (296203/1000000)⟩⟩, ⟨.polynomial 79, [17, 100, 52, 32, 73], ⟨36, true, (51843/500000)⟩⟩, ⟨.polynomial 80, [104, 6, 103, 16, 52], ⟨358, true, (1641/10000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (1641/10000)⟩, ⟨36, true, (51843/500000)⟩, ⟨569, true, (296203/1000000)⟩, ⟨489, true, (164653/500000)⟩, ⟨149, true, (307551/1000000)⟩, ⟨145, true, (141973/500000)⟩, ⟨139, true, (182323/500000)⟩, ⟨138, true, (331617/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [104, 6, 9, 7, 53], ⟨389, true, (249127/1000000)⟩⟩, ⟨.polynomial 12, [18, 102, 9, 103, 74], ⟨356, true, (34453/200000)⟩⟩, ⟨.polynomial 13, [57, 5, 20, 106, 78], ⟨248, true, (77067/500000)⟩⟩, ⟨.polynomial 14, [114, 6, 0, 7, 84], ⟨148, true, (138927/500000)⟩⟩, ⟨.polynomial 16, [23, 112, 122, 18, 94], ⟨357, true, (144927/1000000)⟩⟩, ⟨.polynomial 82, [67, 0, 123, 22, 92], ⟨157, true, (100207/1000000)⟩⟩, ⟨.polynomial 83, [25, 100, 124, 4, 41], ⟨357, true, (153123/1000000)⟩⟩, ⟨.polynomial 19, [127, 11, 123, 118, 87], ⟨14, true, (17659/100000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (17659/100000)⟩, ⟨357, true, (153123/1000000)⟩, ⟨157, true, (100207/1000000)⟩, ⟨357, true, (144927/1000000)⟩, ⟨148, true, (138927/500000)⟩, ⟨248, true, (77067/500000)⟩, ⟨356, true, (34453/200000)⟩, ⟨389, true, (249127/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [62, 103, 124, 25, 81], ⟨15, true, (26551/200000)⟩⟩, ⟨.polynomial 84, [24, 53, 50, 11, 40], ⟨69, true, (165629/1000000)⟩⟩, ⟨.polynomial 85, [120, 12, 119, 56, 50], ⟨269, true, (170011/1000000)⟩⟩, ⟨.polynomial 86, [23, 103, 21, 107, 79], ⟨279, true, (204677/1000000)⟩⟩, ⟨.polynomial 86, [24, 104, 22, 108, 23], ⟨478, true, (15107/100000)⟩⟩, ⟨.polynomial 21, [29, 16, 127, 117, 84], ⟨48, true, (235317/1000000)⟩⟩, ⟨.polynomial 87, [133, 18, 130, 32, 98], ⟨129, true, (6187/40000)⟩⟩, ⟨.polynomial 88, [12, 5, 18, 52, 33, 130, 94], ⟨46, true, (157769/1000000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (157769/1000000)⟩, ⟨129, true, (6187/40000)⟩, ⟨48, true, (235317/1000000)⟩, ⟨478, true, (15107/100000)⟩, ⟨279, true, (204677/1000000)⟩, ⟨269, true, (170011/1000000)⟩, ⟨69, true, (165629/1000000)⟩, ⟨15, true, (26551/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [20, 17, 22, 0, 25, 57, 69], ⟨69, true, (38187/200000)⟩⟩, ⟨.polynomial 90, [121, 0, 20, 18, 26, 132, 88], ⟨46, true, (16729/100000)⟩⟩, ⟨.polynomial 91, [113, 19, 24, 33, 26, 59, 93], ⟨69, true, (8259/40000)⟩⟩, ⟨.polynomial 26, [32, 134, 128, 5, 129, 136, 108], ⟨456, true, (185593/1000000)⟩⟩, ⟨.polynomial 92, [119, 133, 20, 130, 124, 129, 72], ⟨268, true, (53201/500000)⟩⟩, ⟨.polynomial 33, [13, 14, 118, 40, 59, 126, 96], ⟨47, true, (16437/125000)⟩⟩, ⟨.polynomial 93, [18, 123, 25, 124, 26, 73, 86], ⟨346, true, (165019/1000000)⟩⟩, ⟨.polynomial 34, [82, 120, 131, 15, 141, 134, 93], ⟨27, true, (210739/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (210739/1000000)⟩, ⟨346, true, (165019/1000000)⟩, ⟨47, true, (16437/125000)⟩, ⟨268, true, (53201/500000)⟩, ⟨456, true, (185593/1000000)⟩, ⟨69, true, (8259/40000)⟩, ⟨46, true, (16729/100000)⟩, ⟨69, true, (38187/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (210739/1000000)⟩, ⟨346, true, (165019/1000000)⟩, ⟨47, true, (16437/125000)⟩, ⟨268, true, (53201/500000)⟩, ⟨456, true, (185593/1000000)⟩, ⟨69, true, (8259/40000)⟩, ⟨46, true, (16729/100000)⟩, ⟨129, true, (6187/40000)⟩, ⟨478, true, (15107/100000)⟩, ⟨279, true, (204677/1000000)⟩, ⟨269, true, (170011/1000000)⟩, ⟨15, true, (26551/200000)⟩, ⟨14, true, (17659/100000)⟩, ⟨357, true, (153123/1000000)⟩, ⟨157, true, (100207/1000000)⟩, ⟨148, true, (138927/500000)⟩, ⟨248, true, (77067/500000)⟩, ⟨356, true, (34453/200000)⟩, ⟨389, true, (249127/1000000)⟩, ⟨358, true, (1641/10000)⟩, ⟨36, true, (51843/500000)⟩, ⟨569, true, (296203/1000000)⟩, ⟨489, true, (164653/500000)⟩, ⟨149, true, (307551/1000000)⟩, ⟨145, true, (141973/500000)⟩, ⟨139, true, (182323/500000)⟩, ⟨138, true, (331617/1000000)⟩, ⟨247, true, (337089/1000000)⟩, ⟨56, true, (2697/8000)⟩, ⟨135, true, (44321/62500)⟩, ⟨249, true, (710053/1000000)⟩, ⟨35, true, (44321/62500)⟩, ⟨367, true, (54643/500000)⟩, ⟨137, true, (5816/15625)⟩, ⟨378, true, (158677/1000000)⟩, ⟨347, true, (51983/250000)⟩, ⟨137, false, (535713/1000000)⟩, ⟨67, true, (1209/8000)⟩, ⟨156, false, (34999/62500)⟩, ⟨468, true, (74541/500000)⟩, ⟨146, false, (89563/200000)⟩, ⟨56, false, (13383/25000)⟩, ⟨26, true, (1969/15625)⟩, ⟨17, true, (28087/250000)⟩, ⟨689, false, (89759/200000)⟩, ⟨179, true, (121551/1000000)⟩, ⟨169, true, (89323/500000)⟩, ⟨469, true, (18827/50000)⟩, ⟨146, true, (125477/500000)⟩, ⟨368, true, (119417/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (127193/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (234189602071/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 39, 41, 42, 43, 44, 45, 47, 49, 51, 53, 55, 56, 57, 59, 61, 62, 63, 66, 68, 70, 72, 75, 77, 78, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141, 142, 144, 145] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [103, 47, 7, 6, 100, 95, 40], ⟨29, true, (155293/1000000)⟩⟩, ⟨.polynomial 95, [35, 83, 80, 30, 19, 15, 55], ⟨379, true, (140183/1000000)⟩⟩, ⟨.polynomial 96, [92, 47, 24, 35, 20, 86, 65], ⟨178, true, (21777/100000)⟩⟩, ⟨.polynomial 37, [99, 102, 15, 6, 106, 42, 81], ⟨168, true, (65027/500000)⟩⟩, ⟨.polynomial 97, [95, 0, 28, 53, 33, 43, 54], ⟨568, true, (111071/500000)⟩⟩, ⟨.polynomial 98, [95, 15, 21, 93, 102, 52, 49], ⟨234, true, (145197/1000000)⟩⟩, ⟨.polynomial 99, [21, 94, 32, 53, 96, 52, 56], ⟨689, true, (58017/250000)⟩⟩, ⟨.polynomial 39, [38, 52, 18, 5, 58, 87, 69], ⟨79, true, (138507/1000000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (138507/1000000)⟩, ⟨689, true, (58017/250000)⟩, ⟨234, true, (145197/1000000)⟩, ⟨568, true, (111071/500000)⟩, ⟨168, true, (65027/500000)⟩, ⟨178, true, (21777/100000)⟩, ⟨379, true, (140183/1000000)⟩, ⟨29, true, (155293/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [37, 87, 34, 88, 27, 53, 62], ⟨379, true, (154863/1000000)⟩⟩, ⟨.polynomial 42, [9, 111, 102], ⟨25, true, (396739/1000000)⟩⟩, ⟨.polynomial 100, [30, 47, 42], ⟨37, true, (364097/1000000)⟩⟩, ⟨.polynomial 101, [31, 110, 60], ⟨38, true, (316103/1000000)⟩⟩, ⟨.polynomial 102, [32, 17, 100], ⟨39, true, (403161/1000000)⟩⟩, ⟨.polynomial 43, [15, 115, 100], ⟨45, true, (39687/125000)⟩⟩, ⟨.polynomial 44, [16, 6, 97], ⟨49, true, (363003/1000000)⟩⟩, ⟨.polynomial 103, [113, 25, 103], ⟨239, true, (356011/1000000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (356011/1000000)⟩, ⟨49, true, (363003/1000000)⟩, ⟨45, true, (39687/125000)⟩, ⟨39, true, (403161/1000000)⟩, ⟨38, true, (316103/1000000)⟩, ⟨37, true, (364097/1000000)⟩, ⟨25, true, (396739/1000000)⟩, ⟨379, true, (154863/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [111, 110, 20], ⟨245, true, (371593/1000000)⟩⟩, ⟨.polynomial 49, [111, 20, 12], ⟨258, true, (52693/125000)⟩⟩, ⟨.polynomial 104, [19, 107, 66], ⟨134, true, (508973/1000000)⟩⟩, ⟨.polynomial 52, [32, 10, 99], ⟨359, true, (200493/500000)⟩⟩, ⟨.polynomial 53, [109, 69, 16], ⟨138, true, (342471/1000000)⟩⟩, ⟨.polynomial 105, [108, 105, 35], ⟨145, true, (286207/1000000)⟩⟩, ⟨.polynomial 55, [30, 105, 101], ⟨489, true, (33707/100000)⟩⟩, ⟨.polynomial 106, [7, 83], ⟨123, true, (152121/1000000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (152121/1000000)⟩, ⟨489, true, (33707/100000)⟩, ⟨145, true, (286207/1000000)⟩, ⟨138, true, (342471/1000000)⟩, ⟨359, true, (200493/500000)⟩, ⟨134, true, (508973/1000000)⟩, ⟨258, true, (52693/125000)⟩, ⟨245, true, (371593/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 107, [45, 65], ⟨59, true, (35301/250000)⟩⟩, ⟨.polynomial 60, [36], ⟨13, true, (26551/200000)⟩⟩, ⟨.polynomial 61, [4], ⟨134, false, (713793/1000000)⟩⟩, ⟨.polynomial 61, [8], ⟨145, false, (491027/1000000)⟩⟩, ⟨.polynomial 62, [57], ⟨345, false, (18179/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [107, 124, 35, 71, 17, 126, 119], ⟨368, true, (124687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [107, 123, 132, 30, 16, 13], ⟨457, true, (4697/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [108, 124, 133, 31, 132, 13], ⟨578, true, (121319/1000000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (121319/1000000)⟩, ⟨457, true, (4697/50000)⟩, ⟨368, true, (124687/1000000)⟩, ⟨345, false, (18179/62500)⟩, ⟨145, false, (491027/1000000)⟩, ⟨134, false, (713793/1000000)⟩, ⟨13, true, (26551/200000)⟩, ⟨59, true, (35301/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [108, 35, 131, 74, 18, 15, 118], ⟨456, true, (186243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [109, 36, 132, 75, 45, 129, 48], ⟨146, true, (268049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [110, 37, 133, 76, 36, 61, 42], ⟨467, true, (171917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [111, 38, 134, 77, 20, 65, 12], ⟨469, true, (407189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [112, 39, 135, 78, 28, 45, 115], ⟨679, true, (60757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [111, 54, 65, 57, 137, 62, 119], ⟨169, true, (25219/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [112, 51, 140, 27, 49, 67], ⟨157, true, (12807/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [112, 9, 138, 59, 82, 72, 36], ⟨167, true, (37757/200000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (37757/200000)⟩, ⟨157, true, (12807/125000)⟩, ⟨169, true, (25219/125000)⟩, ⟨679, true, (60757/500000)⟩, ⟨469, true, (407189/1000000)⟩, ⟨467, true, (171917/1000000)⟩, ⟨146, true, (268049/1000000)⟩, ⟨456, true, (186243/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨167, true, (37757/200000)⟩, ⟨157, true, (12807/125000)⟩, ⟨169, true, (25219/125000)⟩, ⟨679, true, (60757/500000)⟩, ⟨469, true, (407189/1000000)⟩, ⟨467, true, (171917/1000000)⟩, ⟨146, true, (268049/1000000)⟩, ⟨456, true, (186243/1000000)⟩, ⟨578, true, (121319/1000000)⟩, ⟨457, true, (4697/50000)⟩, ⟨368, true, (124687/1000000)⟩, ⟨345, false, (18179/62500)⟩, ⟨145, false, (491027/1000000)⟩, ⟨134, false, (713793/1000000)⟩, ⟨13, true, (26551/200000)⟩, ⟨59, true, (35301/250000)⟩, ⟨123, true, (152121/1000000)⟩, ⟨489, true, (33707/100000)⟩, ⟨138, true, (342471/1000000)⟩, ⟨359, true, (200493/500000)⟩, ⟨134, true, (508973/1000000)⟩, ⟨245, true, (371593/1000000)⟩, ⟨239, true, (356011/1000000)⟩, ⟨39, true, (403161/1000000)⟩, ⟨38, true, (316103/1000000)⟩, ⟨25, true, (396739/1000000)⟩, ⟨379, true, (154863/1000000)⟩, ⟨689, true, (58017/250000)⟩, ⟨234, true, (145197/1000000)⟩, ⟨168, true, (65027/500000)⟩, ⟨178, true, (21777/100000)⟩, ⟨29, true, (155293/1000000)⟩, ⟨346, true, (165019/1000000)⟩, ⟨47, true, (16437/125000)⟩, ⟨268, true, (53201/500000)⟩, ⟨69, true, (8259/40000)⟩, ⟨46, true, (16729/100000)⟩, ⟨279, true, (204677/1000000)⟩, ⟨269, true, (170011/1000000)⟩, ⟨15, true, (26551/200000)⟩, ⟨14, true, (17659/100000)⟩, ⟨357, true, (153123/1000000)⟩, ⟨148, true, (138927/500000)⟩, ⟨248, true, (77067/500000)⟩, ⟨149, true, (307551/1000000)⟩, ⟨139, true, (182323/500000)⟩, ⟨247, true, (337089/1000000)⟩, ⟨56, true, (2697/8000)⟩, ⟨135, true, (44321/62500)⟩, ⟨35, true, (44321/62500)⟩, ⟨367, true, (54643/500000)⟩, ⟨137, true, (5816/15625)⟩, ⟨347, true, (51983/250000)⟩, ⟨137, false, (535713/1000000)⟩, ⟨156, false, (34999/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨245, false, (154978939307/250000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨45, false, (302926937999/500000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 27, 28, 30, 31, 33, 34, 36, 37, 39, 41, 42, 43, 45, 46, 49, 50, 51, 52, 53, 55, 56, 63, 65, 67, 68, 69, 71, 72, 73, 75, 76, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 143, 144] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 9, 103, 33, 102, 44, 85], ⟨179, true, (62967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 8, 97, 98, 105, 41, 40], ⟨16, true, (6969/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [73, 6, 40, 99, 73], ⟨269, false, (339537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [74, 7, 41, 100, 24, 91], ⟨456, true, (23811/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [75, 90, 41, 50, 26, 70], ⟨379, false, (78093/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [76, 91, 42, 51, 48, 22], ⟨478, true, (152379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [19, 12, 97, 38, 17, 18], ⟨456, false, (70377/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [20, 13, 98, 39, 68, 24, 62], ⟨689, false, (221701/500000)⟩⟩]
def state23 : List Endpoint := [⟨689, false, (221701/500000)⟩, ⟨456, false, (70377/200000)⟩, ⟨478, true, (152379/1000000)⟩, ⟨379, false, (78093/250000)⟩, ⟨456, true, (23811/125000)⟩, ⟨269, false, (339537/1000000)⟩, ⟨16, true, (6969/62500)⟩, ⟨179, true, (62967/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 94, 34, 60, 22, 48, 110], ⟨17, true, (29019/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [74, 10, 60, 50, 114, 34, 113], ⟨27, true, (11363/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [63, 10, 60, 101, 23, 97], ⟨146, false, (428119/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [74, 13, 101, 102, 88, 50, 26], ⟨56, false, (26563/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 14, 102, 103, 60, 31], ⟨356, true, (22027/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 15, 103, 104, 105, 55, 30], ⟨468, true, (32217/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [74, 13, 100, 101, 27, 77], ⟨137, false, (4253/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 14, 101, 102, 1, 44, 42], ⟨678, true, (80613/500000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (80613/500000)⟩, ⟨137, false, (4253/8000)⟩, ⟨468, true, (32217/200000)⟩, ⟨356, true, (22027/125000)⟩, ⟨56, false, (26563/50000)⟩, ⟨146, false, (428119/1000000)⟩, ⟨27, true, (11363/50000)⟩, ⟨17, true, (29019/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [74, 98, 102, 10, 59, 87], ⟨247, false, (51811/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [71, 17, 101, 18, 110, 37, 49], ⟨347, true, (54379/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 48, 26, 19, 65, 16, 119], ⟨67, true, (20813/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [75, 101, 102, 27, 68, 43, 42], ⟨37, true, (397489/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [76, 102, 103, 28, 68, 38, 65], ⟨137, true, (406023/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [77, 103, 104, 29, 8, 31, 111], ⟨367, true, (111459/1000000)⟩⟩, ⟨.polynomial 63, [0, 106], ⟨35, true, (711309/1000000)⟩⟩, ⟨.polynomial 64, [117, 26], ⟨249, true, (180341/250000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (180341/250000)⟩, ⟨35, true, (711309/1000000)⟩, ⟨367, true, (111459/1000000)⟩, ⟨137, true, (406023/1000000)⟩, ⟨37, true, (397489/1000000)⟩, ⟨67, true, (20813/125000)⟩, ⟨347, true, (54379/250000)⟩, ⟨247, false, (51811/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨249, true, (180341/250000)⟩, ⟨35, true, (711309/1000000)⟩, ⟨367, true, (111459/1000000)⟩, ⟨137, true, (406023/1000000)⟩, ⟨37, true, (397489/1000000)⟩, ⟨67, true, (20813/125000)⟩, ⟨347, true, (54379/250000)⟩, ⟨247, false, (51811/100000)⟩, ⟨678, true, (80613/500000)⟩, ⟨137, false, (4253/8000)⟩, ⟨468, true, (32217/200000)⟩, ⟨356, true, (22027/125000)⟩, ⟨56, false, (26563/50000)⟩, ⟨146, false, (428119/1000000)⟩, ⟨27, true, (11363/50000)⟩, ⟨17, true, (29019/250000)⟩, ⟨689, false, (221701/500000)⟩, ⟨456, false, (70377/200000)⟩, ⟨478, true, (152379/1000000)⟩, ⟨379, false, (78093/250000)⟩, ⟨456, true, (23811/125000)⟩, ⟨269, false, (339537/1000000)⟩, ⟨16, true, (6969/62500)⟩, ⟨179, true, (62967/500000)⟩, ⟨167, true, (37757/200000)⟩, ⟨169, true, (25219/125000)⟩, ⟨679, true, (60757/500000)⟩, ⟨469, true, (407189/1000000)⟩, ⟨467, true, (171917/1000000)⟩, ⟨146, true, (268049/1000000)⟩, ⟨457, true, (4697/50000)⟩, ⟨368, true, (124687/1000000)⟩, ⟨345, false, (18179/62500)⟩, ⟨134, false, (713793/1000000)⟩, ⟨13, true, (26551/200000)⟩, ⟨123, true, (152121/1000000)⟩, ⟨359, true, (200493/500000)⟩, ⟨379, true, (154863/1000000)⟩, ⟨234, true, (145197/1000000)⟩, ⟨168, true, (65027/500000)⟩, ⟨29, true, (155293/1000000)⟩, ⟨346, true, (165019/1000000)⟩, ⟨47, true, (16437/125000)⟩, ⟨268, true, (53201/500000)⟩, ⟨69, true, (8259/40000)⟩, ⟨46, true, (16729/100000)⟩, ⟨15, true, (26551/200000)⟩, ⟨357, true, (153123/1000000)⟩, ⟨156, false, (34999/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨34, false, (22737089467/31250000000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 35, 37, 38, 40, 43, 50, 52, 53, 55, 56, 57, 58, 59, 60, 63, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [2, 76], ⟨135, true, (711309/1000000)⟩⟩, ⟨.polynomial 0, [15, 96, 88], ⟨25, true, (20663/50000)⟩⟩, ⟨.polynomial 108, [44, 97, 32], ⟨45, true, (79609/250000)⟩⟩, ⟨.polynomial 67, [98, 8, 79], ⟨56, true, (44063/125000)⟩⟩, ⟨.polynomial 2, [93, 92, 24], ⟨245, true, (47061/125000)⟩⟩, ⟨.polynomial 69, [94, 91, 33], ⟨247, true, (357917/1000000)⟩⟩, ⟨.polynomial 70, [71, 0, 84], ⟨279, false, (388809/1000000)⟩⟩, ⟨.polynomial 71, [93, 50, 15], ⟨278, true, (90157/250000)⟩⟩]
def state26 : List Endpoint := [⟨278, true, (90157/250000)⟩, ⟨279, false, (388809/1000000)⟩, ⟨247, true, (357917/1000000)⟩, ⟨245, true, (47061/125000)⟩, ⟨56, true, (44063/125000)⟩, ⟨45, true, (79609/250000)⟩, ⟨25, true, (20663/50000)⟩, ⟨135, true, (711309/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 109, [49, 91, 37], ⟨134, true, (131517/250000)⟩⟩, ⟨.polynomial 4, [15, 46, 87], ⟨349, true, (465379/1000000)⟩⟩, ⟨.polynomial 73, [93, 41, 49], ⟨138, true, (347741/1000000)⟩⟩, ⟨.polynomial 74, [94, 93, 36], ⟨139, true, (48469/125000)⟩⟩, ⟨.polynomial 76, [91, 90, 35], ⟨149, true, (155967/500000)⟩⟩, ⟨.polynomial 77, [31, 91, 87], ⟨489, true, (338379/1000000)⟩⟩, ⟨.polynomial 78, [90, 89, 40], ⟨569, true, (153757/500000)⟩⟩, ⟨.polynomial 79, [16, 98, 49, 26, 74], ⟨36, true, (106337/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (106337/1000000)⟩, ⟨569, true, (153757/500000)⟩, ⟨489, true, (338379/1000000)⟩, ⟨149, true, (155967/500000)⟩, ⟨139, true, (48469/125000)⟩, ⟨138, true, (347741/1000000)⟩, ⟨349, true, (465379/1000000)⟩, ⟨134, true, (131517/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 80, [101, 5, 100, 15, 49], ⟨358, true, (169607/1000000)⟩⟩, ⟨.polynomial 81, [101, 5, 7, 6, 50], ⟨389, true, (6931/25000)⟩⟩, ⟨.polynomial 12, [17, 100, 54, 101, 75], ⟨356, true, (176561/1000000)⟩⟩, ⟨.polynomial 110, [57, 100, 14, 103, 51], ⟨248, true, (83401/500000)⟩⟩, ⟨.polynomial 14, [110, 6, 0, 7, 85], ⟨148, true, (36183/125000)⟩⟩, ⟨.polynomial 111, [18, 108, 116, 16, 93], ⟨457, true, (5921/62500)⟩⟩, ⟨.polynomial 82, [68, 69, 117, 21, 91], ⟨157, true, (12837/125000)⟩⟩, ⟨.polynomial 83, [24, 99, 118, 4, 35], ⟨357, true, (77713/500000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (77713/500000)⟩, ⟨157, true, (12837/125000)⟩, ⟨457, true, (5921/62500)⟩, ⟨148, true, (36183/125000)⟩, ⟨248, true, (83401/500000)⟩, ⟨356, true, (176561/1000000)⟩, ⟨389, true, (6931/25000)⟩, ⟨358, true, (169607/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [120, 11, 118, 114, 88], ⟨14, true, (177477/1000000)⟩⟩, ⟨.polynomial 112, [59, 4, 0, 14, 58], ⟨18, true, (70149/500000)⟩⟩, ⟨.polynomial 20, [60, 103, 120, 25, 83], ⟨15, true, (133983/1000000)⟩⟩, ⟨.polynomial 113, [72, 115, 23, 116, 44], ⟨26, true, (4293/31250)⟩⟩, ⟨.polynomial 85, [117, 13, 116, 55, 45], ⟨269, true, (188889/1000000)⟩⟩, ⟨.polynomial 85, [118, 14, 117, 56, 50], ⟨456, true, (97879/500000)⟩⟩, ⟨.polynomial 86, [24, 104, 22, 108, 83], ⟨279, true, (110509/500000)⟩⟩, ⟨.polynomial 86, [25, 105, 23, 109, 24], ⟨478, true, (17187/100000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (17187/100000)⟩, ⟨279, true, (110509/500000)⟩, ⟨456, true, (97879/500000)⟩, ⟨269, true, (188889/1000000)⟩, ⟨26, true, (4293/31250)⟩, ⟨15, true, (133983/1000000)⟩, ⟨18, true, (70149/500000)⟩, ⟨14, true, (177477/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 114, [35, 110, 69, 111, 94], ⟨179, true, (131213/1000000)⟩⟩, ⟨.polynomial 87, [73, 20, 127, 33, 100], ⟨129, true, (164033/1000000)⟩⟩, ⟨.polynomial 88, [14, 78, 20, 6, 34, 127, 97], ⟨46, true, (21937/125000)⟩⟩, ⟨.polynomial 89, [22, 19, 23, 0, 25, 57, 68], ⟨69, true, (107251/500000)⟩⟩, ⟨.polynomial 90, [120, 0, 22, 20, 26, 129, 91], ⟨46, true, (35783/200000)⟩⟩, ⟨.polynomial 91, [114, 21, 25, 33, 73, 59, 96], ⟨69, true, (56789/250000)⟩⟩, ⟨.polynomial 92, [119, 130, 21, 127, 122, 126, 70], ⟨268, true, (1137/10000)⟩⟩, ⟨.polynomial 33, [14, 15, 118, 40, 54, 124, 98], ⟨47, true, (133081/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (133081/1000000)⟩, ⟨268, true, (1137/10000)⟩, ⟨69, true, (56789/250000)⟩, ⟨46, true, (35783/200000)⟩, ⟨69, true, (107251/500000)⟩, ⟨46, true, (21937/125000)⟩, ⟨129, true, (164033/1000000)⟩, ⟨179, true, (131213/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 115, [62, 23, 133, 39, 14, 21, 109], ⟨168, true, (130431/1000000)⟩⟩, ⟨.polynomial 116, [39, 44, 128, 75, 136, 76, 100], ⟨27, true, (721/3125)⟩⟩, ⟨.polynomial 93, [21, 124, 28, 125, 29, 73, 91], ⟨346, true, (172263/1000000)⟩⟩, ⟨.polynomial 94, [139, 70, 9, 6, 137, 132, 56], ⟨29, true, (88603/500000)⟩⟩, ⟨.polynomial 117, [43, 12, 33, 22, 27, 123, 95], ⟨347, true, (226809/1000000)⟩⟩, ⟨.polynomial 118, [4, 23, 55, 22, 24, 121, 58], ⟨578, true, (130383/1000000)⟩⟩, ⟨.polynomial 96, [130, 13, 32, 49, 28, 125, 106], ⟨178, true, (243183/1000000)⟩⟩, ⟨.polynomial 119, [132, 140, 44, 78, 48, 57, 117], ⟨568, true, (58059/250000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (58059/250000)⟩, ⟨178, true, (243183/1000000)⟩, ⟨578, true, (130383/1000000)⟩, ⟨347, true, (226809/1000000)⟩, ⟨29, true, (88603/500000)⟩, ⟨346, true, (172263/1000000)⟩, ⟨27, true, (721/3125)⟩, ⟨168, true, (130431/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨568, true, (58059/250000)⟩, ⟨178, true, (243183/1000000)⟩, ⟨578, true, (130383/1000000)⟩, ⟨347, true, (226809/1000000)⟩, ⟨29, true, (88603/500000)⟩, ⟨346, true, (172263/1000000)⟩, ⟨27, true, (721/3125)⟩, ⟨47, true, (133081/1000000)⟩, ⟨268, true, (1137/10000)⟩, ⟨69, true, (56789/250000)⟩, ⟨46, true, (35783/200000)⟩, ⟨179, true, (131213/1000000)⟩, ⟨478, true, (17187/100000)⟩, ⟨279, true, (110509/500000)⟩, ⟨456, true, (97879/500000)⟩, ⟨269, true, (188889/1000000)⟩, ⟨26, true, (4293/31250)⟩, ⟨15, true, (133983/1000000)⟩, ⟨14, true, (177477/1000000)⟩, ⟨357, true, (77713/500000)⟩, ⟨157, true, (12837/125000)⟩, ⟨457, true, (5921/62500)⟩, ⟨148, true, (36183/125000)⟩, ⟨248, true, (83401/500000)⟩, ⟨356, true, (176561/1000000)⟩, ⟨358, true, (169607/1000000)⟩, ⟨36, true, (106337/1000000)⟩, ⟨569, true, (153757/500000)⟩, ⟨139, true, (48469/125000)⟩, ⟨138, true, (347741/1000000)⟩, ⟨134, true, (131517/250000)⟩, ⟨247, true, (357917/1000000)⟩, ⟨56, true, (44063/125000)⟩, ⟨135, true, (711309/1000000)⟩, ⟨249, true, (180341/250000)⟩, ⟨35, true, (711309/1000000)⟩, ⟨367, true, (111459/1000000)⟩, ⟨137, true, (406023/1000000)⟩, ⟨37, true, (397489/1000000)⟩, ⟨247, false, (51811/100000)⟩, ⟨137, false, (4253/8000)⟩, ⟨56, false, (26563/50000)⟩, ⟨17, true, (29019/250000)⟩, ⟨689, false, (221701/500000)⟩, ⟨379, false, (78093/250000)⟩, ⟨167, true, (37757/200000)⟩, ⟨169, true, (25219/125000)⟩, ⟨469, true, (407189/1000000)⟩, ⟨146, true, (268049/1000000)⟩, ⟨368, true, (124687/1000000)⟩, ⟨134, false, (713793/1000000)⟩, ⟨13, true, (26551/200000)⟩, ⟨379, true, (154863/1000000)⟩, ⟨156, false, (34999/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 37, 39, 42, 44, 47, 48, 49, 50, 51, 52, 55, 57, 60, 63, 64, 67, 72, 73, 75, 77, 79, 81, 82, 85, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 120, [33, 97, 17, 49, 51, 0, 74], ⟨168, true, (135007/1000000)⟩⟩, ⟨.polynomial 98, [89, 16, 24, 87, 96, 48, 44], ⟨234, true, (160007/1000000)⟩⟩, ⟨.polynomial 99, [24, 88, 31, 49, 90, 48, 52], ⟨689, true, (65593/250000)⟩⟩, ⟨.polynomial 39, [38, 14, 20, 55, 54, 82, 67], ⟨79, true, (18767/125000)⟩⟩, ⟨.polynomial 121, [34, 82, 33, 86, 92, 15, 48], ⟨148, true, (299217/1000000)⟩⟩, ⟨.polynomial 40, [38, 83, 34, 84, 30, 16, 61], ⟨379, true, (80091/500000)⟩⟩, ⟨.polynomial 42, [12, 105, 97], ⟨25, true, (5209/12500)⟩⟩, ⟨.polynomial 101, [33, 104, 56], ⟨38, true, (40503/125000)⟩⟩]
def state32 : List Endpoint := [⟨38, true, (40503/125000)⟩, ⟨25, true, (5209/12500)⟩, ⟨379, true, (80091/500000)⟩, ⟨148, true, (299217/1000000)⟩, ⟨79, true, (18767/125000)⟩, ⟨689, true, (65593/250000)⟩, ⟨234, true, (160007/1000000)⟩, ⟨168, true, (135007/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 102, [34, 17, 94], ⟨39, true, (426493/1000000)⟩⟩, ⟨.polynomial 43, [16, 108, 30], ⟨45, true, (320817/1000000)⟩⟩, ⟨.polynomial 44, [17, 6, 92], ⟨49, true, (376217/1000000)⟩⟩, ⟨.polynomial 103, [107, 26, 97], ⟨239, true, (374889/1000000)⟩⟩, ⟨.polynomial 47, [105, 104, 26], ⟨245, true, (190879/500000)⟩⟩, ⟨.polynomial 104, [18, 100, 61], ⟨134, true, (8333/15625)⟩⟩, ⟨.polynomial 122, [64, 80, 43], ⟨148, false, (291201/500000)⟩⟩, ⟨.polynomial 51, [18, 9, 97], ⟨349, true, (479991/1000000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (479991/1000000)⟩, ⟨148, false, (291201/500000)⟩, ⟨134, true, (8333/15625)⟩, ⟨245, true, (190879/500000)⟩, ⟨239, true, (374889/1000000)⟩, ⟨49, true, (376217/1000000)⟩, ⟨45, true, (320817/1000000)⟩, ⟨39, true, (426493/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [35, 10, 95], ⟨359, true, (12769/31250)⟩⟩, ⟨.polynomial 53, [104, 66, 16], ⟨138, true, (176347/500000)⟩⟩, ⟨.polynomial 105, [39, 101, 38], ⟨145, true, (4538/15625)⟩⟩, ⟨.polynomial 123, [102, 101, 30], ⟨149, true, (317213/1000000)⟩⟩, ⟨.polynomial 55, [32, 102, 98], ⟨489, true, (35787/100000)⟩⟩, ⟨.polynomial 56, [41, 101, 66], ⟨156, true, (384481/1000000)⟩⟩, ⟨.polynomial 124, [42, 24, 23], ⟨158, true, (238131/500000)⟩⟩, ⟨.polynomial 57, [25, 102, 101], ⟨589, true, (316383/1000000)⟩⟩]
def state34 : List Endpoint := [⟨589, true, (316383/1000000)⟩, ⟨158, true, (238131/500000)⟩, ⟨156, true, (384481/1000000)⟩, ⟨489, true, (35787/100000)⟩, ⟨149, true, (317213/1000000)⟩, ⟨145, true, (4538/15625)⟩, ⟨138, true, (176347/500000)⟩, ⟨359, true, (12769/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 107, [51, 65], ⟨59, true, (147817/1000000)⟩⟩, ⟨.polynomial 60, [42], ⟨13, true, (133983/1000000)⟩⟩, ⟨.polynomial 61, [7], ⟨134, false, (11087/15625)⟩⟩, ⟨.polynomial 61, [13], ⟨145, false, (7292/15625)⟩⟩, ⟨.polynomial 62, [61], ⟨345, false, (288691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [106, 122, 39, 45, 21, 124, 117], ⟨368, true, (31453/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [106, 121, 129, 36, 20, 17], ⟨457, true, (95779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 39, 128, 47, 38, 62, 43], ⟨467, true, (45553/250000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (45553/250000)⟩, ⟨457, true, (95779/1000000)⟩, ⟨368, true, (31453/250000)⟩, ⟨345, false, (288691/1000000)⟩, ⟨145, false, (7292/15625)⟩, ⟨134, false, (11087/15625)⟩, ⟨13, true, (133983/1000000)⟩, ⟨59, true, (147817/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [107, 40, 129, 48, 21, 66, 11], ⟨469, true, (17003/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [108, 41, 130, 49, 29, 46, 111], ⟨679, true, (127457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [108, 58, 66, 60, 132, 62, 115], ⟨169, true, (43277/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [109, 54, 134, 73, 52, 68], ⟨157, true, (51643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [109, 6, 133, 62, 54, 22, 31], ⟨146, true, (34717/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [110, 7, 134, 63, 79, 74, 38], ⟨167, true, (102117/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [77, 6, 128, 131, 138, 56, 80], ⟨16, true, (22461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [109, 6, 54, 132, 109], ⟨269, false, (321651/1000000)⟩⟩]
def state36 : List Endpoint := [⟨269, false, (321651/1000000)⟩, ⟨16, true, (22461/200000)⟩, ⟨167, true, (102117/500000)⟩, ⟨146, true, (34717/125000)⟩, ⟨157, true, (51643/500000)⟩, ⟨169, true, (43277/200000)⟩, ⟨679, true, (127457/1000000)⟩, ⟨469, true, (17003/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨269, false, (321651/1000000)⟩, ⟨16, true, (22461/200000)⟩, ⟨167, true, (102117/500000)⟩, ⟨146, true, (34717/125000)⟩, ⟨157, true, (51643/500000)⟩, ⟨169, true, (43277/200000)⟩, ⟨679, true, (127457/1000000)⟩, ⟨469, true, (17003/40000)⟩, ⟨467, true, (45553/250000)⟩, ⟨457, true, (95779/1000000)⟩, ⟨368, true, (31453/250000)⟩, ⟨345, false, (288691/1000000)⟩, ⟨145, false, (7292/15625)⟩, ⟨134, false, (11087/15625)⟩, ⟨13, true, (133983/1000000)⟩, ⟨59, true, (147817/1000000)⟩, ⟨589, true, (316383/1000000)⟩, ⟨158, true, (238131/500000)⟩, ⟨156, true, (384481/1000000)⟩, ⟨489, true, (35787/100000)⟩, ⟨149, true, (317213/1000000)⟩, ⟨138, true, (176347/500000)⟩, ⟨359, true, (12769/31250)⟩, ⟨349, true, (479991/1000000)⟩, ⟨148, false, (291201/500000)⟩, ⟨245, true, (190879/500000)⟩, ⟨239, true, (374889/1000000)⟩, ⟨39, true, (426493/1000000)⟩, ⟨38, true, (40503/125000)⟩, ⟨25, true, (5209/12500)⟩, ⟨379, true, (80091/500000)⟩, ⟨148, true, (299217/1000000)⟩, ⟨689, true, (65593/250000)⟩, ⟨234, true, (160007/1000000)⟩, ⟨168, true, (135007/1000000)⟩, ⟨178, true, (243183/1000000)⟩, ⟨578, true, (130383/1000000)⟩, ⟨347, true, (226809/1000000)⟩, ⟨29, true, (88603/500000)⟩, ⟨346, true, (172263/1000000)⟩, ⟨47, true, (133081/1000000)⟩, ⟨268, true, (1137/10000)⟩, ⟨69, true, (56789/250000)⟩, ⟨46, true, (35783/200000)⟩, ⟨179, true, (131213/1000000)⟩, ⟨478, true, (17187/100000)⟩, ⟨279, true, (110509/500000)⟩, ⟨269, true, (188889/1000000)⟩, ⟨15, true, (133983/1000000)⟩, ⟨14, true, (177477/1000000)⟩, ⟨357, true, (77713/500000)⟩, ⟨356, true, (176561/1000000)⟩, ⟨358, true, (169607/1000000)⟩, ⟨139, true, (48469/125000)⟩, ⟨247, true, (357917/1000000)⟩, ⟨56, true, (44063/125000)⟩, ⟨135, true, (711309/1000000)⟩, ⟨35, true, (711309/1000000)⟩, ⟨367, true, (111459/1000000)⟩, ⟨137, true, (406023/1000000)⟩, ⟨137, false, (4253/8000)⟩, ⟨156, false, (34999/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨389, false, (554513774043/1000000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 64, 65, 68, 71, 72, 73, 75, 76, 77, 80, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [78, 7, 47, 101, 25, 92], ⟨456, true, (50887/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [79, 91, 47, 55, 27, 74], ⟨379, false, (146197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [15, 5, 97, 41, 70, 21, 64], ⟨689, false, (219907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [76, 93, 33, 40, 17, 52, 108], ⟨17, true, (14631/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [76, 22, 99, 55, 15, 16], ⟨456, false, (333877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [77, 9, 64, 55, 113, 34, 112], ⟨27, true, (49817/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [66, 8, 64, 101, 19, 97], ⟨146, false, (84081/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [77, 12, 101, 102, 89, 55, 22], ⟨56, false, (106003/200000)⟩⟩]
def state37 : List Endpoint := [⟨56, false, (106003/200000)⟩, ⟨146, false, (84081/200000)⟩, ⟨27, true, (49817/200000)⟩, ⟨456, false, (333877/1000000)⟩, ⟨17, true, (14631/125000)⟩, ⟨689, false, (219907/500000)⟩, ⟨379, false, (146197/500000)⟩, ⟨456, true, (50887/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [78, 13, 102, 103, 64, 30], ⟨356, true, (177771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [79, 14, 103, 104, 105, 40, 28], ⟨468, true, (83889/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [80, 15, 104, 105, 62, 27, 26], ⟨568, true, (241583/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [78, 55, 101, 102, 24, 81], ⟨137, false, (529229/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [79, 56, 102, 103, 24, 101], ⟨157, false, (244553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [80, 57, 103, 104, 3, 47, 45], ⟨678, true, (86289/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [79, 100, 104, 59, 53, 24, 108], ⟨367, true, (56329/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [76, 17, 103, 19, 63, 7], ⟨57, false, (226437/1000000)⟩⟩]
def state38 : List Endpoint := [⟨57, false, (226437/1000000)⟩, ⟨367, true, (56329/500000)⟩, ⟨678, true, (86289/500000)⟩, ⟨157, false, (244553/1000000)⟩, ⟨137, false, (529229/1000000)⟩, ⟨568, true, (241583/1000000)⟩, ⟨468, true, (83889/500000)⟩, ⟨356, true, (177771/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [80, 51, 52, 20, 71, 17, 120], ⟨67, true, (180057/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [80, 103, 104, 53, 74, 45, 44], ⟨37, true, (409321/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [81, 104, 105, 54, 74, 39, 71], ⟨137, true, (209101/500000)⟩⟩, ⟨.polynomial 63, [4, 107], ⟨35, true, (178127/250000)⟩⟩, ⟨.polynomial 64, [118, 26], ⟨249, true, (727307/1000000)⟩⟩, ⟨.polynomial 65, [6, 109], ⟨135, true, (178127/250000)⟩⟩, ⟨.polynomial 108, [62, 128, 31], ⟨45, true, (16093/50000)⟩⟩, ⟨.polynomial 67, [129, 6, 111], ⟨56, true, (366057/1000000)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (366057/1000000)⟩, ⟨45, true, (16093/50000)⟩, ⟨135, true, (178127/250000)⟩, ⟨249, true, (727307/1000000)⟩, ⟨35, true, (178127/250000)⟩, ⟨137, true, (209101/500000)⟩, ⟨37, true, (409321/1000000)⟩, ⟨67, true, (180057/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨56, true, (366057/1000000)⟩, ⟨45, true, (16093/50000)⟩, ⟨135, true, (178127/250000)⟩, ⟨249, true, (727307/1000000)⟩, ⟨35, true, (178127/250000)⟩, ⟨137, true, (209101/500000)⟩, ⟨37, true, (409321/1000000)⟩, ⟨57, false, (226437/1000000)⟩, ⟨367, true, (56329/500000)⟩, ⟨678, true, (86289/500000)⟩, ⟨157, false, (244553/1000000)⟩, ⟨137, false, (529229/1000000)⟩, ⟨568, true, (241583/1000000)⟩, ⟨468, true, (83889/500000)⟩, ⟨356, true, (177771/1000000)⟩, ⟨56, false, (106003/200000)⟩, ⟨146, false, (84081/200000)⟩, ⟨27, true, (49817/200000)⟩, ⟨456, false, (333877/1000000)⟩, ⟨17, true, (14631/125000)⟩, ⟨689, false, (219907/500000)⟩, ⟨379, false, (146197/500000)⟩, ⟨456, true, (50887/250000)⟩, ⟨269, false, (321651/1000000)⟩, ⟨16, true, (22461/200000)⟩, ⟨167, true, (102117/500000)⟩, ⟨146, true, (34717/125000)⟩, ⟨157, true, (51643/500000)⟩, ⟨169, true, (43277/200000)⟩, ⟨679, true, (127457/1000000)⟩, ⟨469, true, (17003/40000)⟩, ⟨467, true, (45553/250000)⟩, ⟨457, true, (95779/1000000)⟩, ⟨368, true, (31453/250000)⟩, ⟨345, false, (288691/1000000)⟩, ⟨134, false, (11087/15625)⟩, ⟨13, true, (133983/1000000)⟩, ⟨489, true, (35787/100000)⟩, ⟨149, true, (317213/1000000)⟩, ⟨359, true, (12769/31250)⟩, ⟨349, true, (479991/1000000)⟩, ⟨148, false, (291201/500000)⟩, ⟨379, true, (80091/500000)⟩, ⟨234, true, (160007/1000000)⟩, ⟨168, true, (135007/1000000)⟩, ⟨29, true, (88603/500000)⟩, ⟨346, true, (172263/1000000)⟩, ⟨268, true, (1137/10000)⟩, ⟨69, true, (56789/250000)⟩, ⟨46, true, (35783/200000)⟩, ⟨15, true, (133983/1000000)⟩, ⟨357, true, (77713/500000)⟩, ⟨156, false, (34999/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (141143378543/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 43, 44, 46, 47, 48, 54, 57, 58, 62, 63, 65, 66, 67, 72, 74, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [91, 90, 22], ⟨245, true, (97387/250000)⟩⟩, ⟨.polynomial 69, [92, 89, 32], ⟨247, true, (92053/250000)⟩⟩, ⟨.polynomial 70, [70, 0, 82], ⟨279, false, (189257/500000)⟩⟩, ⟨.polynomial 71, [91, 50, 12], ⟨278, true, (189639/500000)⟩⟩, ⟨.polynomial 109, [50, 89, 30], ⟨134, true, (542999/1000000)⟩⟩, ⟨.polynomial 73, [90, 38, 49], ⟨138, true, (353819/1000000)⟩⟩, ⟨.polynomial 74, [91, 90, 34], ⟨139, true, (80477/200000)⟩⟩, ⟨.polynomial 75, [39, 88, 34], ⟨145, true, (58413/200000)⟩⟩]
def state40 : List Endpoint := [⟨145, true, (58413/200000)⟩, ⟨139, true, (80477/200000)⟩, ⟨138, true, (353819/1000000)⟩, ⟨134, true, (542999/1000000)⟩, ⟨278, true, (189639/500000)⟩, ⟨279, false, (189257/500000)⟩, ⟨247, true, (92053/250000)⟩, ⟨245, true, (97387/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 125, [35, 86, 33], ⟨156, true, (10013/25000)⟩⟩, ⟨.polynomial 78, [87, 86, 38], ⟨569, true, (313457/1000000)⟩⟩, ⟨.polynomial 79, [14, 95, 46, 24, 72], ⟨36, true, (53487/500000)⟩⟩, ⟨.polynomial 80, [98, 5, 97, 13, 46], ⟨358, true, (172127/1000000)⟩⟩, ⟨.polynomial 81, [98, 5, 52, 6, 47], ⟨389, true, (292081/1000000)⟩⟩, ⟨.polynomial 126, [15, 21, 64, 98, 24], ⟨356, true, (35797/200000)⟩⟩, ⟨.polynomial 110, [57, 97, 13, 100, 48], ⟨248, true, (35407/200000)⟩⟩, ⟨.polynomial 127, [10, 52, 101, 53, 78], ⟨148, true, (77591/250000)⟩⟩]
def state41 : List Endpoint := [⟨148, true, (77591/250000)⟩, ⟨248, true, (35407/200000)⟩, ⟨356, true, (35797/200000)⟩, ⟨389, true, (292081/1000000)⟩, ⟨358, true, (172127/1000000)⟩, ⟨36, true, (53487/500000)⟩, ⟨569, true, (313457/1000000)⟩, ⟨156, true, (10013/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 111, [17, 105, 112, 15, 90], ⟨457, true, (96983/1000000)⟩⟩, ⟨.polynomial 82, [67, 68, 113, 19, 89], ⟨157, true, (51709/500000)⟩⟩, ⟨.polynomial 83, [22, 96, 114, 4, 33], ⟨357, true, (156427/1000000)⟩⟩, ⟨.polynomial 19, [116, 57, 114, 111, 86], ⟨14, true, (89273/500000)⟩⟩, ⟨.polynomial 20, [56, 99, 115, 22, 80], ⟨15, true, (134369/1000000)⟩⟩, ⟨.polynomial 113, [70, 111, 21, 112, 39], ⟨26, true, (151799/1000000)⟩⟩, ⟨.polynomial 128, [113, 8, 112, 68, 40], ⟨236, true, (48919/500000)⟩⟩, ⟨.polynomial 129, [114, 14, 113, 49, 41], ⟨126, true, (7557/40000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (7557/40000)⟩, ⟨236, true, (48919/500000)⟩, ⟨26, true, (151799/1000000)⟩, ⟨15, true, (134369/1000000)⟩, ⟨14, true, (89273/500000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨157, true, (51709/500000)⟩, ⟨457, true, (96983/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 85, [115, 14, 114, 54, 42], ⟨269, true, (102857/500000)⟩⟩, ⟨.polynomial 85, [116, 15, 115, 55, 48], ⟨456, true, (106767/500000)⟩⟩, ⟨.polynomial 86, [24, 102, 22, 106, 83], ⟨279, true, (229921/1000000)⟩⟩, ⟨.polynomial 86, [25, 103, 23, 107, 24], ⟨478, true, (22957/125000)⟩⟩, ⟨.polynomial 114, [33, 108, 70, 109, 93], ⟨179, true, (67653/500000)⟩⟩, ⟨.polynomial 87, [74, 67, 124, 32, 99], ⟨129, true, (175851/1000000)⟩⟩, ⟨.polynomial 88, [15, 78, 67, 8, 33, 124, 96], ⟨46, true, (48073/250000)⟩⟩, ⟨.polynomial 91, [110, 20, 24, 31, 70, 55, 93], ⟨69, true, (120613/500000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (120613/500000)⟩, ⟨46, true, (48073/250000)⟩, ⟨129, true, (175851/1000000)⟩, ⟨179, true, (67653/500000)⟩, ⟨478, true, (22957/125000)⟩, ⟨279, true, (229921/1000000)⟩, ⟨456, true, (106767/500000)⟩, ⟨269, true, (102857/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [115, 9, 20, 123, 118, 122, 66], ⟨268, true, (58463/500000)⟩⟩, ⟨.polynomial 93, [17, 117, 70, 118, 71, 66, 86], ⟨346, true, (22589/125000)⟩⟩, ⟨.polynomial 94, [131, 64, 4, 3, 129, 125, 50], ⟨29, true, (195039/1000000)⟩⟩, ⟨.polynomial 117, [37, 7, 29, 18, 23, 116, 90], ⟨347, true, (7511/31250)⟩⟩, ⟨.polynomial 130, [30, 116, 23, 117, 29, 8, 101], ⟨189, true, (84249/250000)⟩⟩, ⟨.polynomial 131, [17, 115, 118, 37, 56, 11, 89], ⟨47, true, (67539/500000)⟩⟩, ⟨.polynomial 118, [82, 21, 51, 20, 22, 116, 54], ⟨578, true, (70537/500000)⟩⟩, ⟨.polynomial 96, [125, 10, 76, 44, 26, 120, 102], ⟨178, true, (131321/500000)⟩⟩]
def state44 : List Endpoint := [⟨178, true, (131321/500000)⟩, ⟨578, true, (70537/500000)⟩, ⟨47, true, (67539/500000)⟩, ⟨189, true, (84249/250000)⟩, ⟨347, true, (7511/31250)⟩, ⟨29, true, (195039/1000000)⟩, ⟨346, true, (22589/125000)⟩, ⟨268, true, (58463/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨178, true, (131321/500000)⟩, ⟨578, true, (70537/500000)⟩, ⟨47, true, (67539/500000)⟩, ⟨189, true, (84249/250000)⟩, ⟨347, true, (7511/31250)⟩, ⟨29, true, (195039/1000000)⟩, ⟨346, true, (22589/125000)⟩, ⟨268, true, (58463/500000)⟩, ⟨69, true, (120613/500000)⟩, ⟨46, true, (48073/250000)⟩, ⟨179, true, (67653/500000)⟩, ⟨478, true, (22957/125000)⟩, ⟨279, true, (229921/1000000)⟩, ⟨456, true, (106767/500000)⟩, ⟨269, true, (102857/500000)⟩, ⟨126, true, (7557/40000)⟩, ⟨236, true, (48919/500000)⟩, ⟨26, true, (151799/1000000)⟩, ⟨15, true, (134369/1000000)⟩, ⟨14, true, (89273/500000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨157, true, (51709/500000)⟩, ⟨457, true, (96983/1000000)⟩, ⟨148, true, (77591/250000)⟩, ⟨248, true, (35407/200000)⟩, ⟨356, true, (35797/200000)⟩, ⟨36, true, (53487/500000)⟩, ⟨145, true, (58413/200000)⟩, ⟨139, true, (80477/200000)⟩, ⟨138, true, (353819/1000000)⟩, ⟨134, true, (542999/1000000)⟩, ⟨247, true, (92053/250000)⟩, ⟨56, true, (366057/1000000)⟩, ⟨135, true, (178127/250000)⟩, ⟨249, true, (727307/1000000)⟩, ⟨35, true, (178127/250000)⟩, ⟨137, true, (209101/500000)⟩, ⟨37, true, (409321/1000000)⟩, ⟨57, false, (226437/1000000)⟩, ⟨367, true, (56329/500000)⟩, ⟨157, false, (244553/1000000)⟩, ⟨137, false, (529229/1000000)⟩, ⟨568, true, (241583/1000000)⟩, ⟨468, true, (83889/500000)⟩, ⟨27, true, (49817/200000)⟩, ⟨17, true, (14631/125000)⟩, ⟨689, false, (219907/500000)⟩, ⟨379, false, (146197/500000)⟩, ⟨167, true, (102117/500000)⟩, ⟨146, true, (34717/125000)⟩, ⟨169, true, (43277/200000)⟩, ⟨469, true, (17003/40000)⟩, ⟨368, true, (31453/250000)⟩, ⟨134, false, (11087/15625)⟩, ⟨13, true, (133983/1000000)⟩, ⟨148, false, (291201/500000)⟩, ⟨379, true, (80091/500000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 34, 35, 38, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 57, 59, 60, 61, 65, 66, 68, 70, 73, 75, 76, 81, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 120, [33, 97, 18, 52, 54, 42, 76], ⟨168, true, (68601/500000)⟩⟩, ⟨.polynomial 97, [92, 0, 28, 53, 34, 44, 54], ⟨568, true, (31349/125000)⟩⟩, ⟨.polynomial 98, [92, 16, 26, 90, 98, 53, 48], ⟨234, true, (2669/15625)⟩⟩, ⟨.polynomial 99, [26, 91, 32, 54, 93, 53, 56], ⟨689, true, (140499/500000)⟩⟩, ⟨.polynomial 39, [39, 14, 22, 60, 58, 85, 70], ⟨79, true, (77421/500000)⟩⟩, ⟨.polynomial 121, [35, 85, 34, 89, 95, 15, 52], ⟨148, true, (328281/1000000)⟩⟩, ⟨.polynomial 121, [36, 86, 35, 90, 96, 16, 61], ⟨379, true, (164813/1000000)⟩⟩, ⟨.polynomial 132, [24, 16, 102], ⟨24, true, (437091/1000000)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (437091/1000000)⟩, ⟨379, true, (164813/1000000)⟩, ⟨148, true, (328281/1000000)⟩, ⟨79, true, (77421/500000)⟩, ⟨689, true, (140499/500000)⟩, ⟨234, true, (2669/15625)⟩, ⟨568, true, (31349/125000)⟩, ⟨168, true, (68601/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 133, [25, 105, 15], ⟨28, true, (14469/40000)⟩⟩, ⟨.polynomial 101, [35, 106, 61], ⟨38, true, (162893/500000)⟩⟩, ⟨.polynomial 102, [36, 18, 98], ⟨39, true, (1103/2500)⟩⟩, ⟨.polynomial 43, [13, 110, 33], ⟨45, true, (325061/1000000)⟩⟩, ⟨.polynomial 44, [14, 7, 96], ⟨49, true, (9573/25000)⟩⟩, ⟨.polynomial 103, [29, 27, 101], ⟨239, true, (49569/125000)⟩⟩, ⟨.polynomial 47, [109, 108, 27], ⟨245, true, (199767/500000)⟩⟩, ⟨.polynomial 134, [30, 22, 14], ⟨128, true, (443053/1000000)⟩⟩]
def state46 : List Endpoint := [⟨128, true, (443053/1000000)⟩, ⟨245, true, (199767/500000)⟩, ⟨239, true, (49569/125000)⟩, ⟨49, true, (9573/25000)⟩, ⟨45, true, (325061/1000000)⟩, ⟨39, true, (1103/2500)⟩, ⟨38, true, (162893/500000)⟩, ⟨28, true, (14469/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 104, [22, 105, 65], ⟨134, true, (68931/125000)⟩⟩, ⟨.polynomial 122, [70, 85, 46], ⟨148, false, (572099/1000000)⟩⟩, ⟨.polynomial 51, [22, 11, 102], ⟨349, true, (99633/200000)⟩⟩, ⟨.polynomial 53, [108, 71, 18], ⟨138, true, (178007/500000)⟩⟩, ⟨.polynomial 135, [83, 67, 100], ⟨389, false, (274809/500000)⟩⟩, ⟨.polynomial 105, [43, 106, 42], ⟨145, true, (293401/1000000)⟩⟩, ⟨.polynomial 123, [107, 106, 32], ⟨149, true, (160653/500000)⟩⟩, ⟨.polynomial 55, [34, 107, 103], ⟨489, true, (46207/125000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (46207/125000)⟩, ⟨149, true, (160653/500000)⟩, ⟨145, true, (293401/1000000)⟩, ⟨389, false, (274809/500000)⟩, ⟨138, true, (178007/500000)⟩, ⟨349, true, (99633/200000)⟩, ⟨148, false, (572099/1000000)⟩, ⟨134, true, (68931/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [45, 106, 72], ⟨156, true, (100163/250000)⟩⟩, ⟨.polynomial 60, [43], ⟨13, true, (134369/1000000)⟩⟩, ⟨.polynomial 61, [4], ⟨134, false, (706599/1000000)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (56069/125000)⟩⟩, ⟨.polynomial 62, [61], ⟨345, false, (71873/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [108, 124, 38, 46, 19, 125, 119], ⟨368, true, (63031/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [108, 123, 129, 74, 18, 15], ⟨457, true, (98781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [108, 38, 128, 48, 33, 62, 42], ⟨467, true, (47371/250000)⟩⟩]
def state48 : List Endpoint := [⟨467, true, (47371/250000)⟩, ⟨457, true, (98781/1000000)⟩, ⟨368, true, (63031/500000)⟩, ⟨345, false, (71873/250000)⟩, ⟨145, false, (56069/125000)⟩, ⟨134, false, (706599/1000000)⟩, ⟨13, true, (134369/1000000)⟩, ⟨156, true, (100163/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [109, 39, 129, 49, 19, 66, 8], ⟨469, true, (217421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [110, 40, 130, 50, 28, 45, 113], ⟨679, true, (130383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [110, 59, 66, 60, 132, 62, 117], ⟨169, true, (22749/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [111, 55, 134, 72, 53, 68], ⟨157, true, (103649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [111, 6, 133, 62, 55, 19, 30], ⟨146, true, (288953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [112, 7, 134, 63, 82, 73, 37], ⟨167, true, (211959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [110, 5, 52, 133, 138, 57, 136], ⟨16, true, (28489/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [111, 6, 53, 134, 111], ⟨269, false, (77971/250000)⟩⟩]
def state49 : List Endpoint := [⟨269, false, (77971/250000)⟩, ⟨16, true, (28489/250000)⟩, ⟨167, true, (211959/1000000)⟩, ⟨146, true, (288953/1000000)⟩, ⟨157, true, (103649/1000000)⟩, ⟨169, true, (22749/100000)⟩, ⟨679, true, (130383/1000000)⟩, ⟨469, true, (217421/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨269, false, (77971/250000)⟩, ⟨16, true, (28489/250000)⟩, ⟨167, true, (211959/1000000)⟩, ⟨146, true, (288953/1000000)⟩, ⟨157, true, (103649/1000000)⟩, ⟨169, true, (22749/100000)⟩, ⟨679, true, (130383/1000000)⟩, ⟨469, true, (217421/500000)⟩, ⟨467, true, (47371/250000)⟩, ⟨457, true, (98781/1000000)⟩, ⟨368, true, (63031/500000)⟩, ⟨345, false, (71873/250000)⟩, ⟨145, false, (56069/125000)⟩, ⟨134, false, (706599/1000000)⟩, ⟨13, true, (134369/1000000)⟩, ⟨156, true, (100163/250000)⟩, ⟨489, true, (46207/125000)⟩, ⟨149, true, (160653/500000)⟩, ⟨389, false, (274809/500000)⟩, ⟨138, true, (178007/500000)⟩, ⟨349, true, (99633/200000)⟩, ⟨148, false, (572099/1000000)⟩, ⟨128, true, (443053/1000000)⟩, ⟨245, true, (199767/500000)⟩, ⟨239, true, (49569/125000)⟩, ⟨49, true, (9573/25000)⟩, ⟨39, true, (1103/2500)⟩, ⟨38, true, (162893/500000)⟩, ⟨28, true, (14469/40000)⟩, ⟨24, true, (437091/1000000)⟩, ⟨379, true, (164813/1000000)⟩, ⟨148, true, (328281/1000000)⟩, ⟨689, true, (140499/500000)⟩, ⟨234, true, (2669/15625)⟩, ⟨568, true, (31349/125000)⟩, ⟨168, true, (68601/500000)⟩, ⟨178, true, (131321/500000)⟩, ⟨578, true, (70537/500000)⟩, ⟨47, true, (67539/500000)⟩, ⟨189, true, (84249/250000)⟩, ⟨347, true, (7511/31250)⟩, ⟨29, true, (195039/1000000)⟩, ⟨346, true, (22589/125000)⟩, ⟨268, true, (58463/500000)⟩, ⟨69, true, (120613/500000)⟩, ⟨46, true, (48073/250000)⟩, ⟨179, true, (67653/500000)⟩, ⟨478, true, (22957/125000)⟩, ⟨279, true, (229921/1000000)⟩, ⟨269, true, (102857/500000)⟩, ⟨126, true, (7557/40000)⟩, ⟨15, true, (134369/1000000)⟩, ⟨14, true, (89273/500000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨356, true, (35797/200000)⟩, ⟨139, true, (80477/200000)⟩, ⟨247, true, (92053/250000)⟩, ⟨56, true, (366057/1000000)⟩, ⟨135, true, (178127/250000)⟩, ⟨35, true, (178127/250000)⟩, ⟨57, false, (226437/1000000)⟩, ⟨367, true, (56329/500000)⟩, ⟨157, false, (244553/1000000)⟩, ⟨137, false, (529229/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 58, 59, 60, 65, 68, 71, 72, 73, 75, 78, 79, 80, 81, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [79, 7, 49, 102, 23, 93], ⟨456, true, (217193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [80, 92, 49, 57, 25, 75], ⟨379, false, (140577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [15, 5, 98, 44, 20, 18, 66], ⟨689, false, (435573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [77, 94, 33, 43, 17, 55, 108], ⟨17, true, (23577/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [77, 19, 100, 58, 15, 16], ⟨456, false, (20149/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [68, 7, 66, 101, 88, 56, 65], ⟨56, false, (13151/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [69, 8, 67, 102, 64, 59], ⟨356, true, (179161/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [70, 9, 68, 103, 20, 99], ⟨146, false, (415673/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, false, (415673/1000000)⟩, ⟨356, true, (179161/1000000)⟩, ⟨56, false, (13151/25000)⟩, ⟨456, false, (20149/62500)⟩, ⟨17, true, (23577/200000)⟩, ⟨689, false, (435573/1000000)⟩, ⟨379, false, (140577/500000)⟩, ⟨456, true, (217193/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [71, 10, 69, 104, 81, 70], ⟨156, false, (557827/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [80, 14, 104, 105, 106, 40, 25], ⟨468, true, (174263/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [79, 56, 101, 102, 23, 81], ⟨137, false, (105509/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [80, 57, 102, 103, 23, 101], ⟨157, false, (58567/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [81, 58, 103, 104, 2, 47, 44], ⟨678, true, (179993/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [80, 100, 104, 60, 42, 41, 54], ⟨27, true, (66683/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [81, 101, 105, 61, 56, 24, 109], ⟨367, true, (14273/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [6, 17, 104, 19, 66, 9], ⟨57, false, (216057/1000000)⟩⟩]
def state51 : List Endpoint := [⟨57, false, (216057/1000000)⟩, ⟨367, true, (14273/125000)⟩, ⟨27, true, (66683/250000)⟩, ⟨678, true, (179993/1000000)⟩, ⟨157, false, (58567/250000)⟩, ⟨137, false, (105509/200000)⟩, ⟨468, true, (174263/1000000)⟩, ⟨156, false, (557827/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [82, 52, 53, 20, 73, 17, 120], ⟨67, true, (192061/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [82, 104, 105, 54, 76, 44, 43], ⟨37, true, (10401/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [83, 105, 106, 55, 76, 37, 73], ⟨137, true, (212293/500000)⟩⟩, ⟨.polynomial 63, [4, 108], ⟨35, true, (357017/500000)⟩⟩, ⟨.polynomial 65, [5, 109], ⟨135, true, (357017/500000)⟩⟩, ⟨.polynomial 108, [59, 127, 30], ⟨45, true, (326859/1000000)⟩⟩, ⟨.polynomial 67, [128, 5, 111], ⟨56, true, (378061/1000000)⟩⟩, ⟨.polynomial 2, [125, 124, 22], ⟨245, true, (403193/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (403193/1000000)⟩, ⟨56, true, (378061/1000000)⟩, ⟨45, true, (326859/1000000)⟩, ⟨135, true, (357017/500000)⟩, ⟨35, true, (357017/500000)⟩, ⟨137, true, (212293/500000)⟩, ⟨37, true, (10401/25000)⟩, ⟨67, true, (192061/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨245, true, (403193/1000000)⟩, ⟨56, true, (378061/1000000)⟩, ⟨45, true, (326859/1000000)⟩, ⟨135, true, (357017/500000)⟩, ⟨35, true, (357017/500000)⟩, ⟨137, true, (212293/500000)⟩, ⟨37, true, (10401/25000)⟩, ⟨57, false, (216057/1000000)⟩, ⟨367, true, (14273/125000)⟩, ⟨27, true, (66683/250000)⟩, ⟨678, true, (179993/1000000)⟩, ⟨157, false, (58567/250000)⟩, ⟨137, false, (105509/200000)⟩, ⟨468, true, (174263/1000000)⟩, ⟨156, false, (557827/1000000)⟩, ⟨146, false, (415673/1000000)⟩, ⟨356, true, (179161/1000000)⟩, ⟨456, false, (20149/62500)⟩, ⟨17, true, (23577/200000)⟩, ⟨689, false, (435573/1000000)⟩, ⟨379, false, (140577/500000)⟩, ⟨269, false, (77971/250000)⟩, ⟨167, true, (211959/1000000)⟩, ⟨146, true, (288953/1000000)⟩, ⟨157, true, (103649/1000000)⟩, ⟨169, true, (22749/100000)⟩, ⟨679, true, (130383/1000000)⟩, ⟨469, true, (217421/500000)⟩, ⟨467, true, (47371/250000)⟩, ⟨457, true, (98781/1000000)⟩, ⟨368, true, (63031/500000)⟩, ⟨345, false, (71873/250000)⟩, ⟨134, false, (706599/1000000)⟩, ⟨13, true, (134369/1000000)⟩, ⟨489, true, (46207/125000)⟩, ⟨149, true, (160653/500000)⟩, ⟨349, true, (99633/200000)⟩, ⟨148, false, (572099/1000000)⟩, ⟨128, true, (443053/1000000)⟩, ⟨49, true, (9573/25000)⟩, ⟨379, true, (164813/1000000)⟩, ⟨234, true, (2669/15625)⟩, ⟨568, true, (31349/125000)⟩, ⟨168, true, (68601/500000)⟩, ⟨189, true, (84249/250000)⟩, ⟨29, true, (195039/1000000)⟩, ⟨346, true, (22589/125000)⟩, ⟨268, true, (58463/500000)⟩, ⟨69, true, (120613/500000)⟩, ⟨46, true, (48073/250000)⟩, ⟨269, true, (102857/500000)⟩, ⟨126, true, (7557/40000)⟩, ⟨15, true, (134369/1000000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨478, false, (302349403617/1000000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨49, false, (140859146861/200000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 44, 45, 46, 49, 54, 57, 58, 59, 63, 65, 66, 67, 68, 69, 73, 74, 75, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 136, [92, 51, 23], ⟨124, true, (285439/500000)⟩⟩, ⟨.polynomial 69, [93, 90, 29], ⟨247, true, (93871/250000)⟩⟩, ⟨.polynomial 137, [94, 52, 29], ⟨249, true, (183389/250000)⟩⟩, ⟨.polynomial 70, [72, 1, 84], ⟨279, false, (185621/500000)⟩⟩, ⟨.polynomial 71, [93, 51, 14], ⟨278, true, (389919/1000000)⟩⟩, ⟨.polynomial 109, [51, 91, 28], ⟨134, true, (112533/200000)⟩⟩, ⟨.polynomial 138, [18, 92, 14], ⟨167, false, (320361/1000000)⟩⟩, ⟨.polynomial 73, [93, 37, 50], ⟨138, true, (44533/125000)⟩⟩]
def state53 : List Endpoint := [⟨138, true, (44533/125000)⟩, ⟨167, false, (320361/1000000)⟩, ⟨134, true, (112533/200000)⟩, ⟨278, true, (389919/1000000)⟩, ⟨279, false, (185621/500000)⟩, ⟨249, true, (183389/250000)⟩, ⟨247, true, (93871/250000)⟩, ⟨124, true, (285439/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [94, 93, 33], ⟨139, true, (41349/100000)⟩⟩, ⟨.polynomial 75, [38, 91, 33], ⟨145, true, (29543/100000)⟩⟩, ⟨.polynomial 125, [34, 89, 32], ⟨156, true, (12769/31250)⟩⟩, ⟨.polynomial 78, [90, 89, 37], ⟨569, true, (316383/1000000)⟩⟩, ⟨.polynomial 79, [16, 98, 45, 28, 75], ⟨36, true, (53723/500000)⟩⟩, ⟨.polynomial 80, [101, 5, 100, 16, 45], ⟨358, true, (86799/500000)⟩⟩, ⟨.polynomial 81, [101, 5, 50, 6, 46], ⟨389, true, (152797/500000)⟩⟩, ⟨.polynomial 126, [18, 23, 68, 101, 27], ⟨356, true, (45531/250000)⟩⟩]
def state54 : List Endpoint := [⟨356, true, (45531/250000)⟩, ⟨389, true, (152797/500000)⟩, ⟨358, true, (86799/500000)⟩, ⟨36, true, (53723/500000)⟩, ⟨569, true, (316383/1000000)⟩, ⟨156, true, (12769/31250)⟩, ⟨145, true, (29543/100000)⟩, ⟨139, true, (41349/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 110, [57, 100, 16, 103, 47], ⟨248, true, (46421/250000)⟩⟩, ⟨.polynomial 127, [11, 51, 104, 52, 81], ⟨148, true, (164923/500000)⟩⟩, ⟨.polynomial 111, [20, 108, 114, 18, 93], ⟨457, true, (24881/250000)⟩⟩, ⟨.polynomial 82, [71, 72, 115, 22, 92], ⟨157, true, (51909/500000)⟩⟩, ⟨.polynomial 19, [117, 55, 115, 19, 88], ⟨14, true, (45163/250000)⟩⟩, ⟨.polynomial 139, [118, 65, 116, 59, 89], ⟨18, true, (78973/500000)⟩⟩, ⟨.polynomial 20, [55, 102, 117, 25, 83], ⟨15, true, (8417/62500)⟩⟩, ⟨.polynomial 140, [15, 58, 14, 5, 55], ⟨189, true, (355021/1000000)⟩⟩]
def state55 : List Endpoint := [⟨189, true, (355021/1000000)⟩, ⟨15, true, (8417/62500)⟩, ⟨18, true, (78973/500000)⟩, ⟨14, true, (45163/250000)⟩, ⟨157, true, (51909/500000)⟩, ⟨457, true, (24881/250000)⟩, ⟨148, true, (164923/500000)⟩, ⟨248, true, (46421/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 113, [73, 115, 25, 116, 41], ⟨26, true, (164533/1000000)⟩⟩, ⟨.polynomial 128, [117, 9, 116, 71, 42], ⟨236, true, (104669/1000000)⟩⟩, ⟨.polynomial 129, [118, 15, 117, 49, 43], ⟨126, true, (201229/1000000)⟩⟩, ⟨.polynomial 141, [119, 69, 118, 40, 44], ⟨268, true, (61309/500000)⟩⟩, ⟨.polynomial 85, [120, 16, 119, 55, 45], ⟨269, true, (21671/100000)⟩⟩, ⟨.polynomial 85, [121, 17, 120, 56, 50], ⟨456, true, (112003/500000)⟩⟩, ⟨.polynomial 86, [28, 107, 25, 111, 88], ⟨279, true, (235431/1000000)⟩⟩, ⟨.polynomial 86, [29, 108, 26, 112, 27], ⟨478, true, (191741/1000000)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (191741/1000000)⟩, ⟨279, true, (235431/1000000)⟩, ⟨456, true, (112003/500000)⟩, ⟨269, true, (21671/100000)⟩, ⟨268, true, (61309/500000)⟩, ⟨126, true, (201229/1000000)⟩, ⟨236, true, (104669/1000000)⟩, ⟨26, true, (164533/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 114, [37, 113, 72, 114, 98], ⟨179, true, (137883/1000000)⟩⟩, ⟨.polynomial 142, [38, 112, 41, 13, 26], ⟨357, true, (160259/1000000)⟩⟩, ⟨.polynomial 87, [79, 69, 129, 31, 105], ⟨129, true, (92921/500000)⟩⟩, ⟨.polynomial 88, [18, 83, 69, 10, 32, 129, 102], ⟨46, true, (206111/1000000)⟩⟩, ⟨.polynomial 143, [0, 27, 63, 69, 75, 122, 68], ⟨69, true, (126851/500000)⟩⟩, ⟨.polynomial 93, [19, 122, 71, 123, 72, 67, 91], ⟨346, true, (37383/200000)⟩⟩, ⟨.polynomial 94, [135, 65, 3, 2, 133, 130, 53], ⟨29, true, (42049/200000)⟩⟩, ⟨.polynomial 117, [42, 7, 31, 20, 25, 121, 95], ⟨347, true, (250079/1000000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (250079/1000000)⟩, ⟨29, true, (42049/200000)⟩, ⟨346, true, (37383/200000)⟩, ⟨69, true, (126851/500000)⟩, ⟨46, true, (206111/1000000)⟩, ⟨129, true, (92921/500000)⟩, ⟨357, true, (160259/1000000)⟩, ⟨179, true, (137883/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨347, true, (250079/1000000)⟩, ⟨29, true, (42049/200000)⟩, ⟨346, true, (37383/200000)⟩, ⟨69, true, (126851/500000)⟩, ⟨46, true, (206111/1000000)⟩, ⟨357, true, (160259/1000000)⟩, ⟨179, true, (137883/1000000)⟩, ⟨478, true, (191741/1000000)⟩, ⟨279, true, (235431/1000000)⟩, ⟨456, true, (112003/500000)⟩, ⟨269, true, (21671/100000)⟩, ⟨268, true, (61309/500000)⟩, ⟨126, true, (201229/1000000)⟩, ⟨236, true, (104669/1000000)⟩, ⟨26, true, (164533/1000000)⟩, ⟨189, true, (355021/1000000)⟩, ⟨15, true, (8417/62500)⟩, ⟨18, true, (78973/500000)⟩, ⟨14, true, (45163/250000)⟩, ⟨157, true, (51909/500000)⟩, ⟨457, true, (24881/250000)⟩, ⟨148, true, (164923/500000)⟩, ⟨248, true, (46421/250000)⟩, ⟨356, true, (45531/250000)⟩, ⟨389, true, (152797/500000)⟩, ⟨36, true, (53723/500000)⟩, ⟨145, true, (29543/100000)⟩, ⟨139, true, (41349/100000)⟩, ⟨138, true, (44533/125000)⟩, ⟨134, true, (112533/200000)⟩, ⟨247, true, (93871/250000)⟩, ⟨124, true, (285439/500000)⟩, ⟨56, true, (378061/1000000)⟩, ⟨135, true, (357017/500000)⟩, ⟨35, true, (357017/500000)⟩, ⟨137, true, (212293/500000)⟩, ⟨37, true, (10401/25000)⟩, ⟨57, false, (216057/1000000)⟩, ⟨367, true, (14273/125000)⟩, ⟨27, true, (66683/250000)⟩, ⟨157, false, (58567/250000)⟩, ⟨137, false, (105509/200000)⟩, ⟨468, true, (174263/1000000)⟩, ⟨156, false, (557827/1000000)⟩, ⟨146, false, (415673/1000000)⟩, ⟨17, true, (23577/200000)⟩, ⟨689, false, (435573/1000000)⟩, ⟨379, false, (140577/500000)⟩, ⟨167, true, (211959/1000000)⟩, ⟨146, true, (288953/1000000)⟩, ⟨169, true, (22749/100000)⟩, ⟨469, true, (217421/500000)⟩, ⟨368, true, (63031/500000)⟩, ⟨134, false, (706599/1000000)⟩, ⟨13, true, (134369/1000000)⟩, ⟨489, true, (46207/125000)⟩, ⟨148, false, (572099/1000000)⟩, ⟨379, true, (164813/1000000)⟩, ⟨168, true, (68601/500000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨378, false, (8755591771/25000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (78957/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 32, 34, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 58, 59, 60, 62, 63, 65, 67, 70, 72, 73, 74, 77, 80, 83, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 131, [18, 82, 85, 32, 45, 9, 43], ⟨47, true, (70243/500000)⟩⟩, ⟨.polynomial 118, [59, 21, 43, 20, 22, 83, 45], ⟨578, true, (150171/1000000)⟩⟩, ⟨.polynomial 96, [92, 8, 57, 37, 26, 87, 70], ⟨178, true, (34353/125000)⟩⟩, ⟨.polynomial 37, [34, 100, 21, 14, 103, 45, 82], ⟨168, true, (6983/50000)⟩⟩, ⟨.polynomial 97, [95, 0, 30, 56, 37, 46, 57], ⟨568, true, (52003/200000)⟩⟩, ⟨.polynomial 98, [95, 15, 27, 93, 101, 56, 51], ⟨234, true, (178759/1000000)⟩⟩, ⟨.polynomial 99, [27, 94, 34, 57, 96, 56, 59], ⟨689, true, (292599/1000000)⟩⟩, ⟨.polynomial 39, [41, 13, 23, 64, 61, 88, 74], ⟨79, true, (158113/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (158113/1000000)⟩, ⟨689, true, (292599/1000000)⟩, ⟨234, true, (178759/1000000)⟩, ⟨568, true, (52003/200000)⟩, ⟨168, true, (6983/50000)⟩, ⟨178, true, (34353/125000)⟩, ⟨578, true, (150171/1000000)⟩, ⟨47, true, (70243/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 121, [37, 88, 36, 92, 98, 14, 55], ⟨148, true, (349571/1000000)⟩⟩, ⟨.polynomial 121, [38, 89, 37, 93, 99, 15, 65], ⟨379, true, (85897/500000)⟩⟩, ⟨.polynomial 132, [24, 14, 105], ⟨24, true, (115911/250000)⟩⟩, ⟨.polynomial 133, [25, 108, 22], ⟨28, true, (380151/1000000)⟩⟩, ⟨.polynomial 101, [37, 109, 64], ⟨38, true, (81627/250000)⟩⟩, ⟨.polynomial 43, [12, 112, 33], ⟨45, true, (33301/100000)⟩⟩, ⟨.polynomial 44, [13, 6, 98], ⟨49, true, (391599/1000000)⟩⟩, ⟨.polynomial 103, [28, 25, 103], ⟨239, true, (414379/1000000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (414379/1000000)⟩, ⟨49, true, (391599/1000000)⟩, ⟨45, true, (33301/100000)⟩, ⟨38, true, (81627/250000)⟩, ⟨28, true, (380151/1000000)⟩, ⟨24, true, (115911/250000)⟩, ⟨379, true, (85897/500000)⟩, ⟨148, true, (349571/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [111, 110, 25], ⟨245, true, (205003/500000)⟩⟩, ⟨.polynomial 144, [112, 29, 66], ⟨124, true, (291591/500000)⟩⟩, ⟨.polynomial 145, [113, 28, 69], ⟨249, true, (93069/125000)⟩⟩, ⟨.polynomial 145, [114, 92, 29], ⟨469, false, (16563/31250)⟩⟩, ⟨.polynomial 134, [32, 31, 16], ⟨128, true, (463507/1000000)⟩⟩, ⟨.polynomial 146, [32, 31, 14], ⟨289, true, (631927/1000000)⟩⟩, ⟨.polynomial 104, [24, 111, 71], ⟨134, true, (142217/250000)⟩⟩, ⟨.polynomial 122, [76, 92, 51], ⟨148, false, (113337/200000)⟩⟩]
def state60 : List Endpoint := [⟨148, false, (113337/200000)⟩, ⟨134, true, (142217/250000)⟩, ⟨289, true, (631927/1000000)⟩, ⟨128, true, (463507/1000000)⟩, ⟨469, false, (16563/31250)⟩, ⟨249, true, (93069/125000)⟩, ⟨124, true, (291591/500000)⟩, ⟨245, true, (205003/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 51, [24, 14, 108], ⟨349, true, (514873/1000000)⟩⟩, ⟨.polynomial 53, [114, 77, 21], ⟨138, true, (179361/500000)⟩⟩, ⟨.polynomial 135, [90, 73, 106], ⟨389, false, (269189/500000)⟩⟩, ⟨.polynomial 105, [47, 112, 46], ⟨145, true, (148171/500000)⟩⟩, ⟨.polynomial 123, [113, 112, 34], ⟨149, true, (323883/1000000)⟩⟩, ⟨.polynomial 55, [36, 113, 109], ⟨489, true, (377741/1000000)⟩⟩, ⟨.polynomial 56, [49, 112, 78], ⟨156, true, (408777/1000000)⟩⟩, ⟨.polynomial 147, [1, 11], ⟨468, true, (182033/1000000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (182033/1000000)⟩, ⟨156, true, (408777/1000000)⟩, ⟨489, true, (377741/1000000)⟩, ⟨149, true, (323883/1000000)⟩, ⟨145, true, (148171/500000)⟩, ⟨389, false, (269189/500000)⟩, ⟨138, true, (179361/500000)⟩, ⟨349, true, (514873/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [48], ⟨13, true, (8417/62500)⟩⟩, ⟨.polynomial 61, [5], ⟨134, false, (351829/500000)⟩⟩, ⟨.polynomial 61, [11], ⟨145, false, (107783/250000)⟩⟩, ⟨.polynomial 62, [68], ⟨345, false, (142983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [115, 131, 40, 50, 23, 132, 126], ⟨368, true, (31541/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [115, 130, 136, 76, 23, 20], ⟨457, true, (25323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [115, 49, 135, 52, 56, 20, 29], ⟨146, true, (302791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [116, 50, 136, 53, 38, 69, 46], ⟨467, true, (493/2500)⟩⟩]
def state62 : List Endpoint := [⟨467, true, (493/2500)⟩, ⟨146, true, (302791/1000000)⟩, ⟨457, true, (25323/250000)⟩, ⟨368, true, (31541/250000)⟩, ⟨345, false, (142983/500000)⟩, ⟨145, false, (107783/250000)⟩, ⟨134, false, (351829/500000)⟩, ⟨13, true, (8417/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨467, true, (493/2500)⟩, ⟨146, true, (302791/1000000)⟩, ⟨457, true, (25323/250000)⟩, ⟨368, true, (31541/250000)⟩, ⟨345, false, (142983/500000)⟩, ⟨145, false, (107783/250000)⟩, ⟨134, false, (351829/500000)⟩, ⟨13, true, (8417/62500)⟩, ⟨468, true, (182033/1000000)⟩, ⟨156, true, (408777/1000000)⟩, ⟨489, true, (377741/1000000)⟩, ⟨149, true, (323883/1000000)⟩, ⟨389, false, (269189/500000)⟩, ⟨138, true, (179361/500000)⟩, ⟨349, true, (514873/1000000)⟩, ⟨148, false, (113337/200000)⟩, ⟨289, true, (631927/1000000)⟩, ⟨128, true, (463507/1000000)⟩, ⟨249, true, (93069/125000)⟩, ⟨245, true, (205003/500000)⟩, ⟨239, true, (414379/1000000)⟩, ⟨49, true, (391599/1000000)⟩, ⟨28, true, (380151/1000000)⟩, ⟨24, true, (115911/250000)⟩, ⟨379, true, (85897/500000)⟩, ⟨148, true, (349571/1000000)⟩, ⟨79, true, (158113/1000000)⟩, ⟨689, true, (292599/1000000)⟩, ⟨234, true, (178759/1000000)⟩, ⟨568, true, (52003/200000)⟩, ⟨168, true, (6983/50000)⟩, ⟨178, true, (34353/125000)⟩, ⟨578, true, (150171/1000000)⟩, ⟨47, true, (70243/500000)⟩, ⟨29, true, (42049/200000)⟩, ⟨346, true, (37383/200000)⟩, ⟨69, true, (126851/500000)⟩, ⟨46, true, (206111/1000000)⟩, ⟨357, true, (160259/1000000)⟩, ⟨179, true, (137883/1000000)⟩, ⟨478, true, (191741/1000000)⟩, ⟨279, true, (235431/1000000)⟩, ⟨269, true, (21671/100000)⟩, ⟨268, true, (61309/500000)⟩, ⟨126, true, (201229/1000000)⟩, ⟨26, true, (164533/1000000)⟩, ⟨189, true, (355021/1000000)⟩, ⟨15, true, (8417/62500)⟩, ⟨18, true, (78973/500000)⟩, ⟨14, true, (45163/250000)⟩, ⟨356, true, (45531/250000)⟩, ⟨36, true, (53723/500000)⟩, ⟨139, true, (41349/100000)⟩, ⟨247, true, (93871/250000)⟩, ⟨56, true, (378061/1000000)⟩, ⟨135, true, (357017/500000)⟩, ⟨35, true, (357017/500000)⟩, ⟨137, true, (212293/500000)⟩, ⟨37, true, (10401/25000)⟩, ⟨57, false, (216057/1000000)⟩, ⟨367, true, (14273/125000)⟩, ⟨157, false, (58567/250000)⟩, ⟨137, false, (105509/200000)⟩, ⟨17, true, (23577/200000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 63, 65, 67, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 43, 100, 45, 21, 18, 10], ⟨469, true, (278/625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 44, 101, 46, 27, 42, 85], ⟨679, true, (132753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 52, 56, 53, 103, 54, 89], ⟨169, true, (118443/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 41, 105, 61, 50, 58], ⟨157, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 7, 104, 55, 67, 61, 35], ⟨167, true, (216723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 4, 47, 103, 108, 54, 106], ⟨16, true, (5781/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [83, 5, 48, 104, 83], ⟨269, false, (150963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [84, 6, 49, 105, 26, 97], ⟨456, true, (113739/500000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (113739/500000)⟩, ⟨269, false, (150963/500000)⟩, ⟨16, true, (5781/50000)⟩, ⟨167, true, (216723/1000000)⟩, ⟨157, true, (104487/1000000)⟩, ⟨169, true, (118443/500000)⟩, ⟨679, true, (132753/1000000)⟩, ⟨469, true, (278/625)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [85, 96, 49, 61, 28, 80], ⟨379, false, (136467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 10, 102, 44, 13, 14], ⟨456, false, (62337/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [16, 11, 103, 45, 22, 20, 74], ⟨689, false, (428831/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [82, 20, 104, 61, 67, 18], ⟨36, true, (6749/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [74, 7, 72, 105, 92, 59, 71], ⟨56, false, (520311/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [75, 8, 73, 106, 68, 51], ⟨356, true, (457/2500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [76, 9, 74, 107, 20, 103], ⟨146, false, (205457/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [77, 10, 75, 108, 86, 76], ⟨156, false, (552671/1000000)⟩⟩]
def state64 : List Endpoint := [⟨156, false, (552671/1000000)⟩, ⟨146, false, (205457/500000)⟩, ⟨356, true, (457/2500)⟩, ⟨56, false, (520311/1000000)⟩, ⟨36, true, (6749/62500)⟩, ⟨689, false, (428831/1000000)⟩, ⟨456, false, (62337/200000)⟩, ⟨379, false, (136467/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [84, 55, 104, 105, 22, 85], ⟨137, false, (525877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [85, 56, 105, 106, 22, 104], ⟨157, false, (56097/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [86, 57, 106, 107, 26, 48, 45], ⟨678, true, (46589/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [86, 103, 107, 59, 42, 41, 53], ⟨27, true, (284493/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [87, 104, 108, 60, 69, 68, 121], ⟨17, true, (59883/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [88, 105, 109, 61, 56, 24, 113], ⟨367, true, (11529/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [6, 17, 108, 18, 69, 9], ⟨57, false, (103031/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [89, 54, 55, 19, 77, 17, 123], ⟨67, true, (100717/500000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (100717/500000)⟩, ⟨57, false, (103031/500000)⟩, ⟨367, true, (11529/100000)⟩, ⟨17, true, (59883/500000)⟩, ⟨27, true, (284493/1000000)⟩, ⟨678, true, (46589/250000)⟩, ⟨157, false, (56097/250000)⟩, ⟨137, false, (525877/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [89, 108, 109, 56, 79, 37, 76], ⟨137, true, (430011/1000000)⟩⟩, ⟨.polynomial 63, [3, 111], ⟨35, true, (35757/50000)⟩⟩, ⟨.polynomial 65, [4, 112], ⟨135, true, (35757/50000)⟩⟩, ⟨.polynomial 148, [15, 64, 62], ⟨34, true, (50101/100000)⟩⟩, ⟨.polynomial 108, [61, 130, 30], ⟨45, true, (167389/500000)⟩⟩, ⟨.polynomial 67, [131, 5, 115], ⟨56, true, (193717/500000)⟩⟩, ⟨.polynomial 2, [128, 127, 22], ⟨245, true, (206739/500000)⟩⟩, ⟨.polynomial 136, [129, 75, 32], ⟨124, true, (29851/50000)⟩⟩]
def state66 : List Endpoint := [⟨124, true, (29851/50000)⟩, ⟨245, true, (206739/500000)⟩, ⟨56, true, (193717/500000)⟩, ⟨45, true, (167389/500000)⟩, ⟨34, true, (50101/100000)⟩, ⟨135, true, (35757/50000)⟩, ⟨35, true, (35757/50000)⟩, ⟨137, true, (430011/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨124, true, (29851/50000)⟩, ⟨245, true, (206739/500000)⟩, ⟨56, true, (193717/500000)⟩, ⟨45, true, (167389/500000)⟩, ⟨34, true, (50101/100000)⟩, ⟨135, true, (35757/50000)⟩, ⟨35, true, (35757/50000)⟩, ⟨137, true, (430011/1000000)⟩, ⟨67, true, (100717/500000)⟩, ⟨57, false, (103031/500000)⟩, ⟨367, true, (11529/100000)⟩, ⟨17, true, (59883/500000)⟩, ⟨27, true, (284493/1000000)⟩, ⟨678, true, (46589/250000)⟩, ⟨157, false, (56097/250000)⟩, ⟨137, false, (525877/1000000)⟩, ⟨156, false, (552671/1000000)⟩, ⟨146, false, (205457/500000)⟩, ⟨356, true, (457/2500)⟩, ⟨56, false, (520311/1000000)⟩, ⟨689, false, (428831/1000000)⟩, ⟨456, false, (62337/200000)⟩, ⟨379, false, (136467/500000)⟩, ⟨269, false, (150963/500000)⟩, ⟨16, true, (5781/50000)⟩, ⟨167, true, (216723/1000000)⟩, ⟨157, true, (104487/1000000)⟩, ⟨169, true, (118443/500000)⟩, ⟨679, true, (132753/1000000)⟩, ⟨469, true, (278/625)⟩, ⟨467, true, (493/2500)⟩, ⟨146, true, (302791/1000000)⟩, ⟨368, true, (31541/250000)⟩, ⟨345, false, (142983/500000)⟩, ⟨134, false, (351829/500000)⟩, ⟨13, true, (8417/62500)⟩, ⟨468, true, (182033/1000000)⟩, ⟨489, true, (377741/1000000)⟩, ⟨149, true, (323883/1000000)⟩, ⟨349, true, (514873/1000000)⟩, ⟨148, false, (113337/200000)⟩, ⟨289, true, (631927/1000000)⟩, ⟨128, true, (463507/1000000)⟩, ⟨49, true, (391599/1000000)⟩, ⟨379, true, (85897/500000)⟩, ⟨148, true, (349571/1000000)⟩, ⟨234, true, (178759/1000000)⟩, ⟨568, true, (52003/200000)⟩, ⟨168, true, (6983/50000)⟩, ⟨346, true, (37383/200000)⟩, ⟨69, true, (126851/500000)⟩, ⟨46, true, (206111/1000000)⟩, ⟨357, true, (160259/1000000)⟩, ⟨269, true, (21671/100000)⟩, ⟨268, true, (61309/500000)⟩, ⟨189, true, (355021/1000000)⟩, ⟨15, true, (8417/62500)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 42, 43, 46, 47, 48, 49, 53, 56, 57, 60, 61, 62, 67, 68, 69, 70, 74, 75, 78, 79, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [91, 88, 30], ⟨247, true, (479/1250)⟩⟩, ⟨.polynomial 137, [92, 54, 30], ⟨249, true, (75451/100000)⟩⟩, ⟨.polynomial 70, [72, 1, 83], ⟨279, false, (181763/500000)⟩⟩, ⟨.polynomial 71, [91, 57, 16], ⟨278, true, (200987/500000)⟩⟩, ⟨.polynomial 109, [53, 90, 35], ⟨134, true, (291353/500000)⟩⟩, ⟨.polynomial 138, [20, 91, 15], ⟨167, false, (317587/1000000)⟩⟩, ⟨.polynomial 73, [92, 38, 54], ⟨138, true, (44853/125000)⟩⟩, ⟨.polynomial 74, [93, 92, 34], ⟨139, true, (211443/500000)⟩⟩]
def state67 : List Endpoint := [⟨139, true, (211443/500000)⟩, ⟨138, true, (44853/125000)⟩, ⟨167, false, (317587/1000000)⟩, ⟨134, true, (291353/500000)⟩, ⟨278, true, (200987/500000)⟩, ⟨279, false, (181763/500000)⟩, ⟨249, true, (75451/100000)⟩, ⟨247, true, (479/1250)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 125, [34, 87, 33], ⟨156, true, (41421/100000)⟩⟩, ⟨.polynomial 78, [88, 87, 37], ⟨569, true, (318753/1000000)⟩⟩, ⟨.polynomial 79, [16, 96, 45, 28, 74], ⟨36, true, (54107/500000)⟩⟩, ⟨.polynomial 81, [98, 3, 50, 4, 45], ⟨389, true, (159223/500000)⟩⟩, ⟨.polynomial 126, [17, 22, 64, 98, 27], ⟨356, true, (46281/250000)⟩⟩, ⟨.polynomial 110, [59, 97, 14, 100, 46], ⟨248, true, (192603/1000000)⟩⟩, ⟨.polynomial 111, [17, 103, 109, 15, 89], ⟨457, true, (51003/500000)⟩⟩, ⟨.polynomial 82, [71, 67, 110, 20, 88], ⟨157, true, (104609/1000000)⟩⟩]
def state68 : List Endpoint := [⟨157, true, (104609/1000000)⟩, ⟨457, true, (51003/500000)⟩, ⟨248, true, (192603/1000000)⟩, ⟨356, true, (46281/250000)⟩, ⟨389, true, (159223/500000)⟩, ⟨36, true, (54107/500000)⟩, ⟨569, true, (318753/1000000)⟩, ⟨156, true, (41421/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 19, [112, 54, 110, 16, 85], ⟨14, true, (186467/1000000)⟩⟩, ⟨.polynomial 139, [113, 72, 111, 59, 86], ⟨18, true, (165737/1000000)⟩⟩, ⟨.polynomial 20, [53, 98, 112, 23, 80], ⟨15, true, (8431/62500)⟩⟩, ⟨.polynomial 113, [70, 109, 21, 110, 40], ⟨26, true, (1771/10000)⟩⟩, ⟨.polynomial 128, [111, 7, 110, 69, 41], ⟨236, true, (3469/31250)⟩⟩, ⟨.polynomial 129, [112, 12, 111, 52, 42], ⟨126, true, (213937/1000000)⟩⟩, ⟨.polynomial 141, [113, 69, 112, 58, 43], ⟨268, true, (131897/1000000)⟩⟩, ⟨.polynomial 85, [114, 13, 113, 52, 44], ⟨269, true, (227827/1000000)⟩⟩]
def state69 : List Endpoint := [⟨269, true, (227827/1000000)⟩, ⟨268, true, (131897/1000000)⟩, ⟨126, true, (213937/1000000)⟩, ⟨236, true, (3469/31250)⟩, ⟨26, true, (1771/10000)⟩, ⟨15, true, (8431/62500)⟩, ⟨18, true, (165737/1000000)⟩, ⟨14, true, (186467/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 85, [115, 14, 114, 53, 47], ⟨456, true, (235191/1000000)⟩⟩, ⟨.polynomial 86, [24, 102, 21, 106, 22], ⟨478, true, (200869/1000000)⟩⟩, ⟨.polynomial 114, [33, 107, 70, 108, 93], ⟨179, true, (28157/200000)⟩⟩, ⟨.polynomial 142, [34, 106, 37, 11, 21], ⟨357, true, (20487/125000)⟩⟩, ⟨.polynomial 23, [26, 105, 69, 109, 88], ⟨279, true, (48637/200000)⟩⟩, ⟨.polynomial 88, [15, 79, 66, 9, 27, 122, 97], ⟨46, true, (44091/200000)⟩⟩, ⟨.polynomial 149, [54, 16, 123, 30, 12, 121, 106], ⟨168, true, (71171/500000)⟩⟩, ⟨.polynomial 143, [1, 23, 60, 66, 74, 117, 65], ⟨69, true, (431/1600)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (431/1600)⟩, ⟨168, true, (71171/500000)⟩, ⟨46, true, (44091/200000)⟩, ⟨279, true, (48637/200000)⟩, ⟨357, true, (20487/125000)⟩, ⟨179, true, (28157/200000)⟩, ⟨478, true, (200869/1000000)⟩, ⟨456, true, (235191/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨69, true, (431/1600)⟩, ⟨168, true, (71171/500000)⟩, ⟨46, true, (44091/200000)⟩, ⟨279, true, (48637/200000)⟩, ⟨357, true, (20487/125000)⟩, ⟨179, true, (28157/200000)⟩, ⟨478, true, (200869/1000000)⟩, ⟨456, true, (235191/1000000)⟩, ⟨269, true, (227827/1000000)⟩, ⟨268, true, (131897/1000000)⟩, ⟨126, true, (213937/1000000)⟩, ⟨236, true, (3469/31250)⟩, ⟨26, true, (1771/10000)⟩, ⟨15, true, (8431/62500)⟩, ⟨18, true, (165737/1000000)⟩, ⟨14, true, (186467/1000000)⟩, ⟨157, true, (104609/1000000)⟩, ⟨457, true, (51003/500000)⟩, ⟨248, true, (192603/1000000)⟩, ⟨356, true, (46281/250000)⟩, ⟨389, true, (159223/500000)⟩, ⟨36, true, (54107/500000)⟩, ⟨156, true, (41421/100000)⟩, ⟨139, true, (211443/500000)⟩, ⟨138, true, (44853/125000)⟩, ⟨134, true, (291353/500000)⟩, ⟨247, true, (479/1250)⟩, ⟨124, true, (29851/50000)⟩, ⟨56, true, (193717/500000)⟩, ⟨34, true, (50101/100000)⟩, ⟨135, true, (35757/50000)⟩, ⟨137, true, (430011/1000000)⟩, ⟨67, true, (100717/500000)⟩, ⟨57, false, (103031/500000)⟩, ⟨367, true, (11529/100000)⟩, ⟨17, true, (59883/500000)⟩, ⟨27, true, (284493/1000000)⟩, ⟨157, false, (56097/250000)⟩, ⟨137, false, (525877/1000000)⟩, ⟨156, false, (552671/1000000)⟩, ⟨146, false, (205457/500000)⟩, ⟨56, false, (520311/1000000)⟩, ⟨689, false, (428831/1000000)⟩, ⟨379, false, (136467/500000)⟩, ⟨169, true, (118443/500000)⟩, ⟨469, true, (278/625)⟩, ⟨146, true, (302791/1000000)⟩, ⟨368, true, (31541/250000)⟩, ⟨134, false, (351829/500000)⟩, ⟨13, true, (8417/62500)⟩, ⟨468, true, (182033/1000000)⟩, ⟨489, true, (377741/1000000)⟩, ⟨149, true, (323883/1000000)⟩, ⟨148, false, (113337/200000)⟩, ⟨379, true, (85897/500000)⟩, ⟨148, true, (349571/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨135, false, (421043/500000)⟩, ⟨349, false, (45072839247/62500000000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 31, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 59, 61, 63, 64, 66, 67, 68, 69, 70, 72, 76, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 93, [55, 84, 51, 85, 52, 47, 56], ⟨346, true, (3002/15625)⟩⟩, ⟨.polynomial 130, [25, 81, 21, 82, 24, 7, 57], ⟨347, true, (130973/500000)⟩⟩, ⟨.polynomial 131, [17, 80, 83, 30, 37, 9, 41], ⟨47, true, (147539/1000000)⟩⟩, ⟨.polynomial 118, [4, 20, 53, 19, 58, 81, 43], ⟨578, true, (160793/1000000)⟩⟩, ⟨.polynomial 96, [90, 9, 55, 35, 24, 85, 68], ⟨178, true, (284457/1000000)⟩⟩, ⟨.polynomial 37, [32, 97, 20, 14, 100, 55, 80], ⟨168, true, (9263/62500)⟩⟩, ⟨.polynomial 98, [92, 14, 24, 90, 97, 51, 48], ⟨234, true, (187641/1000000)⟩⟩, ⟨.polynomial 99, [62, 91, 31, 52, 93, 51, 55], ⟨689, true, (304331/1000000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (304331/1000000)⟩, ⟨234, true, (187641/1000000)⟩, ⟨168, true, (9263/62500)⟩, ⟨178, true, (284457/1000000)⟩, ⟨578, true, (160793/1000000)⟩, ⟨47, true, (147539/1000000)⟩, ⟨347, true, (130973/500000)⟩, ⟨346, true, (3002/15625)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 150, [37, 13, 23, 62, 57, 88, 56], ⟨79, true, (163563/1000000)⟩⟩, ⟨.polynomial 121, [34, 85, 33, 89, 95, 14, 52], ⟨148, true, (368789/1000000)⟩⟩, ⟨.polynomial 121, [35, 86, 34, 90, 96, 15, 63], ⟨379, true, (177621/1000000)⟩⟩, ⟨.polynomial 100, [32, 43, 45], ⟨37, true, (212469/500000)⟩⟩, ⟨.polynomial 101, [33, 104, 59], ⟨38, true, (163689/500000)⟩⟩, ⟨.polynomial 43, [10, 107, 30], ⟨45, true, (68509/200000)⟩⟩, ⟨.polynomial 44, [11, 5, 94], ⟨49, true, (202051/500000)⟩⟩, ⟨.polynomial 103, [26, 23, 99], ⟨239, true, (86367/200000)⟩⟩]
def state72 : List Endpoint := [⟨239, true, (86367/200000)⟩, ⟨49, true, (202051/500000)⟩, ⟨45, true, (68509/200000)⟩, ⟨38, true, (163689/500000)⟩, ⟨37, true, (212469/500000)⟩, ⟨379, true, (177621/1000000)⟩, ⟨148, true, (368789/1000000)⟩, ⟨79, true, (163563/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 47, [106, 105, 23], ⟨245, true, (421191/1000000)⟩⟩, ⟨.polynomial 144, [107, 27, 63], ⟨124, true, (9527/15625)⟩⟩, ⟨.polynomial 145, [108, 26, 63], ⟨249, true, (765627/1000000)⟩⟩, ⟨.polynomial 145, [109, 88, 27], ⟨469, false, (518899/1000000)⟩⟩, ⟨.polynomial 146, [29, 28, 12], ⟨289, true, (132811/200000)⟩⟩, ⟨.polynomial 104, [20, 106, 67], ⟨134, true, (587919/1000000)⟩⟩, ⟨.polynomial 122, [70, 87, 46], ⟨148, false, (17537/31250)⟩⟩, ⟨.polynomial 151, [71, 46, 83], ⟨349, false, (710479/1000000)⟩⟩]
def state73 : List Endpoint := [⟨349, false, (710479/1000000)⟩, ⟨148, false, (17537/31250)⟩, ⟨134, true, (587919/1000000)⟩, ⟨289, true, (132811/200000)⟩, ⟨469, false, (518899/1000000)⟩, ⟨249, true, (765627/1000000)⟩, ⟨124, true, (9527/15625)⟩, ⟨245, true, (421191/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [22, 13, 104], ⟨349, true, (532567/1000000)⟩⟩, ⟨.polynomial 152, [88, 110, 47], ⟨356, false, (83719/250000)⟩⟩, ⟨.polynomial 53, [111, 73, 20], ⟨138, true, (91843/250000)⟩⟩, ⟨.polynomial 105, [44, 108, 43], ⟨145, true, (59923/200000)⟩⟩, ⟨.polynomial 123, [109, 108, 33], ⟨149, true, (65357/200000)⟩⟩, ⟨.polynomial 55, [35, 109, 105], ⟨489, true, (386869/1000000)⟩⟩, ⟨.polynomial 153, [37, 4], ⟨345, true, (158201/1000000)⟩⟩, ⟨.polynomial 147, [1, 11], ⟨468, true, (47659/250000)⟩⟩]
def state74 : List Endpoint := [⟨468, true, (47659/250000)⟩, ⟨345, true, (158201/1000000)⟩, ⟨489, true, (386869/1000000)⟩, ⟨149, true, (65357/200000)⟩, ⟨145, true, (59923/200000)⟩, ⟨138, true, (91843/250000)⟩, ⟨356, false, (83719/250000)⟩, ⟨349, true, (532567/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨468, true, (47659/250000)⟩, ⟨345, true, (158201/1000000)⟩, ⟨489, true, (386869/1000000)⟩, ⟨149, true, (65357/200000)⟩, ⟨145, true, (59923/200000)⟩, ⟨138, true, (91843/250000)⟩, ⟨349, true, (532567/1000000)⟩, ⟨349, false, (710479/1000000)⟩, ⟨148, false, (17537/31250)⟩, ⟨134, true, (587919/1000000)⟩, ⟨289, true, (132811/200000)⟩, ⟨249, true, (765627/1000000)⟩, ⟨124, true, (9527/15625)⟩, ⟨245, true, (421191/1000000)⟩, ⟨239, true, (86367/200000)⟩, ⟨49, true, (202051/500000)⟩, ⟨45, true, (68509/200000)⟩, ⟨38, true, (163689/500000)⟩, ⟨37, true, (212469/500000)⟩, ⟨379, true, (177621/1000000)⟩, ⟨148, true, (368789/1000000)⟩, ⟨79, true, (163563/1000000)⟩, ⟨689, true, (304331/1000000)⟩, ⟨234, true, (187641/1000000)⟩, ⟨168, true, (9263/62500)⟩, ⟨178, true, (284457/1000000)⟩, ⟨578, true, (160793/1000000)⟩, ⟨47, true, (147539/1000000)⟩, ⟨346, true, (3002/15625)⟩, ⟨69, true, (431/1600)⟩, ⟨46, true, (44091/200000)⟩, ⟨279, true, (48637/200000)⟩, ⟨357, true, (20487/125000)⟩, ⟨179, true, (28157/200000)⟩, ⟨478, true, (200869/1000000)⟩, ⟨269, true, (227827/1000000)⟩, ⟨268, true, (131897/1000000)⟩, ⟨126, true, (213937/1000000)⟩, ⟨236, true, (3469/31250)⟩, ⟨26, true, (1771/10000)⟩, ⟨15, true, (8431/62500)⟩, ⟨18, true, (165737/1000000)⟩, ⟨14, true, (186467/1000000)⟩, ⟨356, true, (46281/250000)⟩, ⟨36, true, (54107/500000)⟩, ⟨139, true, (211443/500000)⟩, ⟨247, true, (479/1250)⟩, ⟨56, true, (193717/500000)⟩, ⟨135, true, (35757/50000)⟩, ⟨137, true, (430011/1000000)⟩, ⟨67, true, (100717/500000)⟩, ⟨57, false, (103031/500000)⟩, ⟨367, true, (11529/100000)⟩, ⟨17, true, (59883/500000)⟩, ⟨27, true, (284493/1000000)⟩, ⟨157, false, (56097/250000)⟩, ⟨137, false, (525877/1000000)⟩, ⟨56, false, (520311/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨348, false, (54087258303/250000000000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨38, false, (229594250489/500000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨25, false, (2131841253/3125000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 51, 53, 55, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [40], ⟨13, true, (8431/62500)⟩⟩, ⟨.polynomial 61, [5], ⟨134, false, (140077/200000)⟩⟩, ⟨.polynomial 61, [11], ⟨145, false, (412081/1000000)⟩⟩, ⟨.polynomial 62, [4], ⟨135, false, (841799/1000000)⟩⟩, ⟨.polynomial 62, [52], ⟨345, false, (14243/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 95, 35, 44, 22, 96, 91], ⟨368, true, (7893/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [80, 94, 100, 60, 22, 19], ⟨457, true, (26029/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 43, 99, 46, 49, 19, 27], ⟨146, true, (80159/250000)⟩⟩]
def state75 : List Endpoint := [⟨146, true, (80159/250000)⟩, ⟨457, true, (26029/250000)⟩, ⟨368, true, (7893/62500)⟩, ⟨345, false, (14243/50000)⟩, ⟨135, false, (841799/1000000)⟩, ⟨145, false, (412081/1000000)⟩, ⟨134, false, (140077/200000)⟩, ⟨13, true, (8431/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 44, 100, 47, 35, 54, 42], ⟨467, true, (103131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [82, 45, 101, 48, 24, 20, 11], ⟨469, true, (457083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [83, 46, 102, 49, 31, 41, 86], ⟨679, true, (136581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 54, 58, 55, 104, 56, 90], ⟨169, true, (30597/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 44, 106, 30, 52, 60], ⟨157, true, (21047/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [84, 7, 105, 57, 84], ⟨36, false, (239901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 8, 106, 58, 67, 63, 39], ⟨167, true, (221411/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [72, 93, 65, 109, 87, 1], ⟨37, false, (583939/1000000)⟩⟩]
def state76 : List Endpoint := [⟨37, false, (583939/1000000)⟩, ⟨167, true, (221411/1000000)⟩, ⟨36, false, (239901/1000000)⟩, ⟨157, true, (21047/200000)⟩, ⟨169, true, (30597/125000)⟩, ⟨679, true, (136581/1000000)⟩, ⟨469, true, (457083/1000000)⟩, ⟨467, true, (103131/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, false⟩, [85, 6, 51, 106, 91, 31], ⟨46, false, (35987/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [86, 7, 52, 107, 112, 59, 110], ⟨16, true, (59179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [87, 8, 53, 108, 87], ⟨269, false, (289643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [88, 9, 54, 109, 32, 101], ⟨456, true, (59891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [89, 10, 55, 110, 87, 22], ⟨689, false, (104051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [90, 101, 52, 67, 44, 27], ⟨347, true, (65953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [91, 102, 53, 68, 36, 29], ⟨379, false, (64937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, false⟩, [92, 103, 54, 69, 91, 85], ⟨179, false, (241133/1000000)⟩⟩]
def state77 : List Endpoint := [⟨179, false, (241133/1000000)⟩, ⟨379, false, (64937/250000)⟩, ⟨347, true, (65953/250000)⟩, ⟨689, false, (104051/250000)⟩, ⟨456, true, (59891/250000)⟩, ⟨269, false, (289643/1000000)⟩, ⟨16, true, (59179/500000)⟩, ⟨46, false, (35987/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [22, 16, 109, 52, 22], ⟨346, false, (286749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [23, 17, 110, 53, 26, 21], ⟨356, false, (8091/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [24, 18, 111, 54, 21, 23], ⟨456, false, (149561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [25, 19, 112, 55, 92, 35], ⟨468, false, (328803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 108, 47, 6, 27, 70, 121], ⟨17, true, (121851/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [85, 14, 81, 114, 101, 69, 80], ⟨56, false, (25771/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,7, false⟩, [86, 15, 82, 115, 14, 1], ⟨67, false, (162969/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [87, 16, 83, 116, 79, 63], ⟨356, true, (185767/1000000)⟩⟩]
def state78 : List Endpoint := [⟨356, true, (185767/1000000)⟩, ⟨67, false, (162969/500000)⟩, ⟨56, false, (25771/50000)⟩, ⟨17, true, (121851/1000000)⟩, ⟨468, false, (328803/1000000)⟩, ⟨456, false, (149561/500000)⟩, ⟨356, false, (8091/25000)⟩, ⟨346, false, (286749/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨356, true, (185767/1000000)⟩, ⟨67, false, (162969/500000)⟩, ⟨56, false, (25771/50000)⟩, ⟨468, false, (328803/1000000)⟩, ⟨456, false, (149561/500000)⟩, ⟨356, false, (8091/25000)⟩, ⟨346, false, (286749/1000000)⟩, ⟨179, false, (241133/1000000)⟩, ⟨379, false, (64937/250000)⟩, ⟨347, true, (65953/250000)⟩, ⟨689, false, (104051/250000)⟩, ⟨456, true, (59891/250000)⟩, ⟨269, false, (289643/1000000)⟩, ⟨16, true, (59179/500000)⟩, ⟨46, false, (35987/100000)⟩, ⟨167, true, (221411/1000000)⟩, ⟨157, true, (21047/200000)⟩, ⟨169, true, (30597/125000)⟩, ⟨679, true, (136581/1000000)⟩, ⟨469, true, (457083/1000000)⟩, ⟨467, true, (103131/500000)⟩, ⟨146, true, (80159/250000)⟩, ⟨457, true, (26029/250000)⟩, ⟨368, true, (7893/62500)⟩, ⟨135, false, (841799/1000000)⟩, ⟨134, false, (140077/200000)⟩, ⟨13, true, (8431/62500)⟩, ⟨468, true, (47659/250000)⟩, ⟨489, true, (386869/1000000)⟩, ⟨149, true, (65357/200000)⟩, ⟨138, true, (91843/250000)⟩, ⟨349, false, (710479/1000000)⟩, ⟨148, false, (17537/31250)⟩, ⟨289, true, (132811/200000)⟩, ⟨379, true, (177621/1000000)⟩, ⟨689, true, (304331/1000000)⟩, ⟨234, true, (187641/1000000)⟩, ⟨168, true, (9263/62500)⟩, ⟨178, true, (284457/1000000)⟩, ⟨578, true, (160793/1000000)⟩, ⟨47, true, (147539/1000000)⟩, ⟨346, true, (3002/15625)⟩, ⟨69, true, (431/1600)⟩, ⟨46, true, (44091/200000)⟩, ⟨357, true, (20487/125000)⟩, ⟨179, true, (28157/200000)⟩, ⟨478, true, (200869/1000000)⟩, ⟨269, true, (227827/1000000)⟩, ⟨268, true, (131897/1000000)⟩, ⟨126, true, (213937/1000000)⟩, ⟨236, true, (3469/31250)⟩, ⟨15, true, (8431/62500)⟩, ⟨18, true, (165737/1000000)⟩, ⟨14, true, (186467/1000000)⟩, ⟨139, true, (211443/500000)⟩, ⟨56, true, (193717/500000)⟩, ⟨135, true, (35757/50000)⟩, ⟨367, true, (11529/100000)⟩, ⟨157, false, (56097/250000)⟩, ⟨137, false, (525877/1000000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 37, 39, 40, 42, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 77, 79, 80, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [59, 15, 57, 84, 25, 80], ⟨146, false, (406529/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [60, 16, 58, 85, 25, 59], ⟨156, false, (548061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [66, 47, 81, 82, 27, 67], ⟨137, false, (524021/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 48, 82, 83, 30, 40, 38], ⟨678, true, (195897/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 79, 83, 50, 57, 56, 95], ⟨17, true, (15269/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [68, 80, 84, 51, 46, 28, 88], ⟨367, true, (58113/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [68, 44, 45, 22, 61, 19, 96], ⟨67, true, (209517/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 82, 83, 46, 63, 37, 61], ⟨137, true, (438661/1000000)⟩⟩]
def state79 : List Endpoint := [⟨137, true, (438661/1000000)⟩, ⟨67, true, (209517/1000000)⟩, ⟨367, true, (58113/500000)⟩, ⟨17, true, (15269/125000)⟩, ⟨678, true, (195897/1000000)⟩, ⟨137, false, (524021/1000000)⟩, ⟨156, false, (548061/1000000)⟩, ⟨146, false, (406529/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 63, [2, 85], ⟨35, true, (179019/250000)⟩⟩, ⟨.polynomial 65, [3, 86], ⟨135, true, (179019/250000)⟩⟩, ⟨.polynomial 108, [50, 102, 32], ⟨45, true, (68931/200000)⟩⟩, ⟨.polynomial 67, [103, 4, 88], ⟨56, true, (395517/1000000)⟩⟩, ⟨.polynomial 154, [62, 98, 6], ⟨237, true, (160117/500000)⟩⟩, ⟨.polynomial 2, [101, 100, 24], ⟨245, true, (106391/250000)⟩⟩, ⟨.polynomial 136, [102, 63, 35], ⟨124, true, (627573/1000000)⟩⟩, ⟨.polynomial 69, [103, 101, 35], ⟨247, true, (196131/500000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (196131/500000)⟩, ⟨124, true, (627573/1000000)⟩, ⟨245, true, (106391/250000)⟩, ⟨237, true, (160117/500000)⟩, ⟨56, true, (395517/1000000)⟩, ⟨45, true, (68931/200000)⟩, ⟨135, true, (179019/250000)⟩, ⟨35, true, (179019/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 137, [104, 63, 35], ⟨249, true, (77791/100000)⟩⟩, ⟨.polynomial 70, [87, 1, 96], ⟨279, false, (11077/31250)⟩⟩, ⟨.polynomial 71, [104, 66, 14], ⟨278, true, (210397/500000)⟩⟩, ⟨.polynomial 109, [60, 103, 40], ⟨134, true, (151441/250000)⟩⟩, ⟨.polynomial 4, [29, 54, 99], ⟨349, true, (534433/1000000)⟩⟩, ⟨.polynomial 138, [18, 105, 15], ⟨167, false, (62959/200000)⟩⟩, ⟨.polynomial 73, [106, 45, 59], ⟨138, true, (45937/125000)⟩⟩, ⟨.polynomial 74, [107, 106, 40], ⟨139, true, (53847/125000)⟩⟩]
def state81 : List Endpoint := [⟨139, true, (53847/125000)⟩, ⟨138, true, (45937/125000)⟩, ⟨167, false, (62959/200000)⟩, ⟨349, true, (534433/1000000)⟩, ⟨134, true, (151441/250000)⟩, ⟨278, true, (210397/500000)⟩, ⟨279, false, (11077/31250)⟩, ⟨249, true, (77791/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 125, [40, 101, 39], ⟨156, true, (209823/500000)⟩⟩, ⟨.polynomial 78, [102, 101, 43], ⟨569, true, (322581/1000000)⟩⟩, ⟨.polynomial 79, [17, 110, 52, 26, 50], ⟨36, true, (108879/1000000)⟩⟩, ⟨.polynomial 126, [17, 21, 71, 111, 24], ⟨356, true, (18791/100000)⟩⟩, ⟨.polynomial 13, [64, 56, 11, 113, 59], ⟨248, true, (51/250)⟩⟩, ⟨.polynomial 155, [15, 48, 117, 110, 99], ⟨456, true, (30243/125000)⟩⟩, ⟨.polynomial 127, [10, 58, 115, 59, 61], ⟨148, true, (2981/8000)⟩⟩, ⟨.polynomial 82, [82, 75, 123, 21, 103], ⟨157, true, (52669/500000)⟩⟩]
def state82 : List Endpoint := [⟨157, true, (52669/500000)⟩, ⟨148, true, (2981/8000)⟩, ⟨456, true, (30243/125000)⟩, ⟨248, true, (51/250)⟩, ⟨356, true, (18791/100000)⟩, ⟨36, true, (108879/1000000)⟩, ⟨569, true, (322581/1000000)⟩, ⟨156, true, (209823/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨157, true, (52669/500000)⟩, ⟨148, true, (2981/8000)⟩, ⟨456, true, (30243/125000)⟩, ⟨248, true, (51/250)⟩, ⟨356, true, (18791/100000)⟩, ⟨36, true, (108879/1000000)⟩, ⟨569, true, (322581/1000000)⟩, ⟨156, true, (209823/500000)⟩, ⟨139, true, (53847/125000)⟩, ⟨138, true, (45937/125000)⟩, ⟨167, false, (62959/200000)⟩, ⟨349, true, (534433/1000000)⟩, ⟨134, true, (151441/250000)⟩, ⟨278, true, (210397/500000)⟩, ⟨279, false, (11077/31250)⟩, ⟨249, true, (77791/100000)⟩, ⟨247, true, (196131/500000)⟩, ⟨124, true, (627573/1000000)⟩, ⟨245, true, (106391/250000)⟩, ⟨237, true, (160117/500000)⟩, ⟨56, true, (395517/1000000)⟩, ⟨45, true, (68931/200000)⟩, ⟨135, true, (179019/250000)⟩, ⟨137, true, (438661/1000000)⟩, ⟨367, true, (58113/500000)⟩, ⟨17, true, (15269/125000)⟩, ⟨137, false, (524021/1000000)⟩, ⟨156, false, (548061/1000000)⟩, ⟨146, false, (406529/1000000)⟩, ⟨67, false, (162969/500000)⟩, ⟨56, false, (25771/50000)⟩, ⟨468, false, (328803/1000000)⟩, ⟨456, false, (149561/500000)⟩, ⟨356, false, (8091/25000)⟩, ⟨346, false, (286749/1000000)⟩, ⟨179, false, (241133/1000000)⟩, ⟨379, false, (64937/250000)⟩, ⟨689, false, (104051/250000)⟩, ⟨269, false, (289643/1000000)⟩, ⟨16, true, (59179/500000)⟩, ⟨46, false, (35987/100000)⟩, ⟨679, true, (136581/1000000)⟩, ⟨469, true, (457083/1000000)⟩, ⟨467, true, (103131/500000)⟩, ⟨146, true, (80159/250000)⟩, ⟨368, true, (7893/62500)⟩, ⟨134, false, (140077/200000)⟩, ⟨13, true, (8431/62500)⟩, ⟨468, true, (47659/250000)⟩, ⟨489, true, (386869/1000000)⟩, ⟨149, true, (65357/200000)⟩, ⟨349, false, (710479/1000000)⟩, ⟨148, false, (17537/31250)⟩, ⟨289, true, (132811/200000)⟩, ⟨379, true, (177621/1000000)⟩, ⟨168, true, (9263/62500)⟩, ⟨346, true, (3002/15625)⟩, ⟨69, true, (431/1600)⟩, ⟨46, true, (44091/200000)⟩, ⟨189, false, (282368606031/500000000000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨489, false, (265103885449/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨139, false, (73234568541/125000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨347, false, (198769400659/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 73, 74, 75, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 156, [21, 76, 90, 2, 30], ⟨457, true, (105843/1000000)⟩⟩, ⟨.polynomial 19, [92, 51, 90, 18, 69], ⟨14, true, (193241/1000000)⟩⟩, ⟨.polynomial 20, [49, 79, 91, 24, 66], ⟨15, true, (3377/25000)⟩⟩, ⟨.polynomial 157, [1, 58, 42, 4, 31], ⟨18, true, (22367/125000)⟩⟩, ⟨.polynomial 140, [13, 54, 12, 5, 50], ⟨189, true, (400651/1000000)⟩⟩, ⟨.polynomial 113, [63, 90, 25, 91, 37], ⟨26, true, (191511/1000000)⟩⟩, ⟨.polynomial 158, [26, 54, 94, 8, 46], ⟨568, true, (68011/250000)⟩⟩, ⟨.polynomial 128, [93, 11, 92, 63, 39], ⟨236, true, (118157/1000000)⟩⟩]
def state83 : List Endpoint := [⟨236, true, (118157/1000000)⟩, ⟨568, true, (68011/250000)⟩, ⟨26, true, (191511/1000000)⟩, ⟨189, true, (400651/1000000)⟩, ⟨18, true, (22367/125000)⟩, ⟨15, true, (3377/25000)⟩, ⟨14, true, (193241/1000000)⟩, ⟨457, true, (105843/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 129, [94, 15, 93, 52, 40], ⟨126, true, (230161/1000000)⟩⟩, ⟨.polynomial 159, [95, 85, 94, 52, 41], ⟨267, true, (93043/1000000)⟩⟩, ⟨.polynomial 141, [96, 3, 95, 58, 42], ⟨268, true, (143851/1000000)⟩⟩, ⟨.polynomial 85, [97, 17, 96, 53, 43], ⟨269, true, (48481/200000)⟩⟩, ⟨.polynomial 85, [98, 18, 97, 54, 50], ⟨456, true, (125169/500000)⟩⟩, ⟨.polynomial 160, [96, 55, 95, 57, 47], ⟨169, true, (126117/500000)⟩⟩, ⟨.polynomial 161, [33, 92, 30, 68, 28], ⟨347, true, (14029/50000)⟩⟩, ⟨.polynomial 86, [31, 89, 28, 93, 29], ⟨478, true, (213319/1000000)⟩⟩]
def state84 : List Endpoint := [⟨478, true, (213319/1000000)⟩, ⟨347, true, (14029/50000)⟩, ⟨169, true, (126117/500000)⟩, ⟨456, true, (125169/500000)⟩, ⟨269, true, (48481/200000)⟩, ⟨268, true, (143851/1000000)⟩, ⟨267, true, (93043/1000000)⟩, ⟨126, true, (230161/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 114, [39, 94, 70, 95, 82], ⟨179, true, (36043/250000)⟩⟩, ⟨.polynomial 142, [40, 93, 41, 17, 27], ⟨357, true, (33697/200000)⟩⟩, ⟨.polynomial 23, [33, 92, 71, 96, 80], ⟨279, true, (63231/250000)⟩⟩, ⟨.polynomial 88, [22, 76, 68, 13, 34, 107, 86], ⟨46, true, (119391/500000)⟩⟩, ⟨.polynomial 162, [99, 25, 43, 0, 5, 59, 66], ⟨67, true, (8457/40000)⟩⟩, ⟨.polynomial 149, [60, 24, 109, 38, 17, 107, 94], ⟨168, true, (151421/1000000)⟩⟩, ⟨.polynomial 93, [23, 104, 71, 105, 72, 67, 81], ⟨346, true, (49537/250000)⟩⟩, ⟨.polynomial 131, [21, 99, 102, 43, 48, 10, 50], ⟨47, true, (155701/1000000)⟩⟩]
def state85 : List Endpoint := [⟨47, true, (155701/1000000)⟩, ⟨346, true, (49537/250000)⟩, ⟨168, true, (151421/1000000)⟩, ⟨67, true, (8457/40000)⟩, ⟨46, true, (119391/500000)⟩, ⟨279, true, (63231/250000)⟩, ⟨357, true, (33697/200000)⟩, ⟨179, true, (36043/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 118, [2, 23, 72, 24, 25, 100, 52], ⟨578, true, (10879/62500)⟩⟩, ⟨.polynomial 163, [109, 11, 74, 108, 36, 3, 53], ⟨389, true, (172633/500000)⟩⟩, ⟨.polynomial 96, [110, 9, 75, 49, 0, 105, 77], ⟨178, true, (12117/40000)⟩⟩, ⟨.polynomial 37, [44, 115, 25, 16, 118, 75, 100], ⟨168, true, (79331/500000)⟩⟩, ⟨.polynomial 98, [112, 16, 31, 110, 115, 70, 65], ⟨234, true, (100941/500000)⟩⟩, ⟨.polynomial 99, [30, 111, 38, 71, 113, 15, 75], ⟨689, true, (64561/200000)⟩⟩, ⟨.polynomial 164, [28, 71, 69, 108, 10, 13, 58], ⟨79, true, (176681/1000000)⟩⟩, ⟨.polynomial 121, [43, 105, 40, 109, 115, 14, 67], ⟨148, true, (100021/250000)⟩⟩]
def state86 : List Endpoint := [⟨148, true, (100021/250000)⟩, ⟨79, true, (176681/1000000)⟩, ⟨689, true, (64561/200000)⟩, ⟨234, true, (100941/500000)⟩, ⟨168, true, (79331/500000)⟩, ⟨178, true, (12117/40000)⟩, ⟨389, true, (172633/500000)⟩, ⟨578, true, (10879/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨148, true, (100021/250000)⟩, ⟨79, true, (176681/1000000)⟩, ⟨689, true, (64561/200000)⟩, ⟨234, true, (100941/500000)⟩, ⟨168, true, (79331/500000)⟩, ⟨178, true, (12117/40000)⟩, ⟨578, true, (10879/62500)⟩, ⟨47, true, (155701/1000000)⟩, ⟨346, true, (49537/250000)⟩, ⟨67, true, (8457/40000)⟩, ⟨46, true, (119391/500000)⟩, ⟨279, true, (63231/250000)⟩, ⟨357, true, (33697/200000)⟩, ⟨179, true, (36043/250000)⟩, ⟨478, true, (213319/1000000)⟩, ⟨347, true, (14029/50000)⟩, ⟨169, true, (126117/500000)⟩, ⟨456, true, (125169/500000)⟩, ⟨269, true, (48481/200000)⟩, ⟨268, true, (143851/1000000)⟩, ⟨267, true, (93043/1000000)⟩, ⟨126, true, (230161/1000000)⟩, ⟨236, true, (118157/1000000)⟩, ⟨26, true, (191511/1000000)⟩, ⟨189, true, (400651/1000000)⟩, ⟨18, true, (22367/125000)⟩, ⟨15, true, (3377/25000)⟩, ⟨14, true, (193241/1000000)⟩, ⟨457, true, (105843/1000000)⟩, ⟨157, true, (52669/500000)⟩, ⟨36, true, (108879/1000000)⟩, ⟨138, true, (45937/125000)⟩, ⟨134, true, (151441/250000)⟩, ⟨245, true, (106391/250000)⟩, ⟨56, true, (395517/1000000)⟩, ⟨135, true, (179019/250000)⟩, ⟨137, true, (438661/1000000)⟩, ⟨367, true, (58113/500000)⟩, ⟨137, false, (524021/1000000)⟩, ⟨146, false, (406529/1000000)⟩, ⟨67, false, (162969/500000)⟩, ⟨56, false, (25771/50000)⟩, ⟨468, false, (328803/1000000)⟩, ⟨456, false, (149561/500000)⟩, ⟨356, false, (8091/25000)⟩, ⟨346, false, (286749/1000000)⟩, ⟨179, false, (241133/1000000)⟩, ⟨16, true, (59179/500000)⟩, ⟨469, true, (457083/1000000)⟩, ⟨467, true, (103131/500000)⟩, ⟨146, true, (80159/250000)⟩, ⟨368, true, (7893/62500)⟩, ⟨489, true, (386869/1000000)⟩, ⟨148, false, (17537/31250)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨35, false, (421043/500000)⟩, ⟨28, false, (133511269823/250000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 37, 41, 44, 50, 52, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 71, 74, 75, 76, 77, 81, 84, 92, 93, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 121, [32, 65, 31, 69, 75, 13, 53], ⟨379, true, (92591/500000)⟩⟩, ⟨.polynomial 165, [28, 3, 48, 53, 11, 25, 40], ⟨89, true, (250703/500000)⟩⟩, ⟨.polynomial 41, [36, 67, 69, 0, 83, 4, 42], ⟨589, true, (13921/40000)⟩⟩, ⟨.polynomial 166, [36, 5, 79, 55, 80, 0, 46], ⟨289, true, (687743/1000000)⟩⟩, ⟨.polynomial 167, [66, 85, 16], ⟨37, false, (580601/1000000)⟩⟩, ⟨.polynomial 100, [35, 14, 42], ⟨37, true, (43653/100000)⟩⟩, ⟨.polynomial 101, [36, 85, 57], ⟨38, true, (328167/1000000)⟩⟩, ⟨.polynomial 43, [14, 88, 35], ⟨45, true, (22159/62500)⟩⟩]
def state87 : List Endpoint := [⟨45, true, (22159/62500)⟩, ⟨38, true, (328167/1000000)⟩, ⟨37, true, (43653/100000)⟩, ⟨37, false, (580601/1000000)⟩, ⟨289, true, (687743/1000000)⟩, ⟨589, true, (13921/40000)⟩, ⟨89, true, (250703/500000)⟩, ⟨379, true, (92591/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 44, [15, 9, 77], ⟨49, true, (212691/500000)⟩⟩, ⟨.polynomial 45, [90, 18, 76], ⟨56, true, (15897/40000)⟩⟩, ⟨.polynomial 103, [32, 28, 83], ⟨239, true, (226781/500000)⟩⟩, ⟨.polynomial 47, [88, 87, 28], ⟨245, true, (218169/500000)⟩⟩, ⟨.polynomial 144, [89, 33, 62], ⟨124, true, (643797/1000000)⟩⟩, ⟨.polynomial 48, [90, 33, 62], ⟨247, true, (78461/200000)⟩⟩, ⟨.polynomial 145, [91, 32, 62], ⟨249, true, (99061/125000)⟩⟩, ⟨.polynomial 145, [92, 75, 33], ⟨469, false, (504321/1000000)⟩⟩]
def state88 : List Endpoint := [⟨469, false, (504321/1000000)⟩, ⟨249, true, (99061/125000)⟩, ⟨247, true, (78461/200000)⟩, ⟨124, true, (643797/1000000)⟩, ⟨245, true, (218169/500000)⟩, ⟨239, true, (226781/500000)⟩, ⟨56, true, (15897/40000)⟩, ⟨49, true, (212691/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 168, [76, 12, 68], ⟨248, true, (117443/500000)⟩⟩, ⟨.polynomial 104, [25, 91, 67], ⟨134, true, (76473/125000)⟩⟩, ⟨.polynomial 169, [63, 91, 2], ⟨349, false, (69807/100000)⟩⟩, ⟨.polynomial 51, [34, 18, 88], ⟨349, true, (279381/500000)⟩⟩, ⟨.polynomial 52, [32, 19, 86], ⟨359, true, (446667/1000000)⟩⟩, ⟨.polynomial 53, [95, 72, 25], ⟨138, true, (7559/20000)⟩⟩, ⟨.polynomial 54, [96, 95, 38], ⟨139, true, (219117/500000)⟩⟩, ⟨.polynomial 170, [61, 22, 69], ⟨139, false, (144993/250000)⟩⟩]
def state89 : List Endpoint := [⟨139, false, (144993/250000)⟩, ⟨139, true, (219117/500000)⟩, ⟨138, true, (7559/20000)⟩, ⟨359, true, (446667/1000000)⟩, ⟨349, true, (279381/500000)⟩, ⟨349, false, (69807/100000)⟩, ⟨134, true, (76473/125000)⟩, ⟨248, true, (117443/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 105, [52, 94, 53], ⟨145, true, (304181/1000000)⟩⟩, ⟨.polynomial 123, [95, 94, 38], ⟨149, true, (82543/250000)⟩⟩, ⟨.polynomial 171, [10, 78, 28], ⟨468, true, (205353/1000000)⟩⟩, ⟨.polynomial 171, [69, 11, 29], ⟨489, false, (510319/1000000)⟩⟩, ⟨.polynomial 55, [42, 97, 93], ⟨489, true, (399319/1000000)⟩⟩, ⟨.polynomial 153, [46, 73], ⟨345, true, (8557/50000)⟩⟩, ⟨.polynomial 60, [56], ⟨13, true, (3377/25000)⟩⟩, ⟨.polynomial 61, [6], ⟨134, false, (695819/1000000)⟩⟩]
def state90 : List Endpoint := [⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨345, true, (8557/50000)⟩, ⟨489, true, (399319/1000000)⟩, ⟨489, false, (510319/1000000)⟩, ⟨468, true, (205353/1000000)⟩, ⟨149, true, (82543/250000)⟩, ⟨145, true, (304181/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 61, [14], ⟨145, false, (48527/125000)⟩⟩, ⟨.polynomial 62, [3], ⟨135, false, (41443/50000)⟩⟩, ⟨.polynomial 62, [69], ⟨345, false, (70981/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [99, 112, 45, 58, 28, 113, 110], ⟨368, true, (79/625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [99, 55, 115, 59, 63, 23, 36], ⟨146, true, (86469/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [100, 56, 116, 60, 44, 23, 51], ⟨467, true, (43513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [101, 57, 117, 61, 29, 23, 9], ⟨469, true, (237403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [101, 51, 120, 33, 65, 74], ⟨157, true, (10611/100000)⟩⟩]
def state91 : List Endpoint := [⟨157, true, (10611/100000)⟩, ⟨469, true, (237403/500000)⟩, ⟨467, true, (43513/200000)⟩, ⟨146, true, (86469/250000)⟩, ⟨368, true, (79/625)⟩, ⟨345, false, (70981/250000)⟩, ⟨135, false, (41443/50000)⟩, ⟨145, false, (48527/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨157, true, (10611/100000)⟩, ⟨469, true, (237403/500000)⟩, ⟨467, true, (43513/200000)⟩, ⟨146, true, (86469/250000)⟩, ⟨368, true, (79/625)⟩, ⟨345, false, (70981/250000)⟩, ⟨135, false, (41443/50000)⟩, ⟨145, false, (48527/125000)⟩, ⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨489, true, (399319/1000000)⟩, ⟨489, false, (510319/1000000)⟩, ⟨468, true, (205353/1000000)⟩, ⟨149, true, (82543/250000)⟩, ⟨139, false, (144993/250000)⟩, ⟨139, true, (219117/500000)⟩, ⟨138, true, (7559/20000)⟩, ⟨359, true, (446667/1000000)⟩, ⟨349, true, (279381/500000)⟩, ⟨349, false, (69807/100000)⟩, ⟨248, true, (117443/500000)⟩, ⟨247, true, (78461/200000)⟩, ⟨245, true, (218169/500000)⟩, ⟨239, true, (226781/500000)⟩, ⟨56, true, (15897/40000)⟩, ⟨45, true, (22159/62500)⟩, ⟨37, false, (580601/1000000)⟩, ⟨379, true, (92591/500000)⟩, ⟨689, true, (64561/200000)⟩, ⟨234, true, (100941/500000)⟩, ⟨168, true, (79331/500000)⟩, ⟨178, true, (12117/40000)⟩, ⟨578, true, (10879/62500)⟩, ⟨47, true, (155701/1000000)⟩, ⟨346, true, (49537/250000)⟩, ⟨67, true, (8457/40000)⟩, ⟨46, true, (119391/500000)⟩, ⟨279, true, (63231/250000)⟩, ⟨357, true, (33697/200000)⟩, ⟨478, true, (213319/1000000)⟩, ⟨456, true, (125169/500000)⟩, ⟨269, true, (48481/200000)⟩, ⟨267, true, (93043/1000000)⟩, ⟨126, true, (230161/1000000)⟩, ⟨236, true, (118157/1000000)⟩, ⟨18, true, (22367/125000)⟩, ⟨14, true, (193241/1000000)⟩, ⟨135, true, (179019/250000)⟩, ⟨137, true, (438661/1000000)⟩, ⟨367, true, (58113/500000)⟩, ⟨137, false, (524021/1000000)⟩, ⟨56, false, (25771/50000)⟩, ⟨589, false, (289444200369/500000000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨358, false, (183681/500000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨58, false, (81535947559/100000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 26, 28, 29, 30, 32, 35, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 57, 58, 60, 61, 62, 65, 67, 75, 76, 77, 78, 81, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [51, 63, 35, 77, 59, 75], ⟨78, false, (25217/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [52, 64, 36, 78, 26, 41], ⟨457, true, (54571/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [53, 65, 37, 79, 47, 55, 32], ⟨178, false, (6576/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 4, 44, 76, 81, 49, 79], ⟨16, true, (7621/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [62, 5, 45, 77, 62], ⟨246, false, (24503/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [63, 6, 46, 78, 63], ⟨269, false, (3399/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [64, 7, 47, 79, 28, 73], ⟨456, true, (128509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [65, 8, 48, 80, 63, 17], ⟨689, false, (97813/250000)⟩⟩]
def state92 : List Endpoint := [⟨689, false, (97813/250000)⟩, ⟨456, true, (128509/500000)⟩, ⟨269, false, (3399/12500)⟩, ⟨246, false, (24503/200000)⟩, ⟨16, true, (7621/62500)⟩, ⟨178, false, (6576/15625)⟩, ⟨457, true, (54571/500000)⟩, ⟨78, false, (25217/50000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [66, 73, 45, 29, 37, 26], ⟨347, true, (141701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 12, 79, 43, 17], ⟨346, false, (256943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 13, 80, 44, 15, 17], ⟨456, false, (35561/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [19, 14, 81, 45, 17, 18], ⟨156, false, (133483/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,8, false⟩, [20, 15, 82, 46, 67, 80, 65], ⟨568, false, (448533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,7, true⟩, [21, 16, 83, 47, 61, 79], ⟨167, true, (115239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [22, 17, 84, 48, 29, 27], ⟨169, true, (52393/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 80, 42, 6, 24, 61, 91], ⟨17, true, (125197/1000000)⟩⟩]
def state93 : List Endpoint := [⟨17, true, (125197/1000000)⟩, ⟨169, true, (52393/200000)⟩, ⟨167, true, (115239/500000)⟩, ⟨568, false, (448533/1000000)⟩, ⟨156, false, (133483/250000)⟩, ⟨456, false, (35561/125000)⟩, ⟨346, false, (256943/1000000)⟩, ⟨347, true, (141701/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [35, 81, 43, 7, 31, 29], ⟨179, true, (14597/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [23, 17, 65, 55, 22, 25], ⟨347, false, (24297/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,7, false⟩, [68, 4, 67, 88, 44, 2], ⟨67, false, (321017/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [69, 5, 68, 89, 27, 85], ⟨146, false, (80299/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [74, 3, 85, 86, 28, 34], ⟨137, false, (520153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [32, 82, 86, 60, 67, 66, 97], ⟨17, true, (7933/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [33, 83, 87, 61, 56, 26, 91], ⟨367, true, (14781/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [34, 84, 88, 62, 26, 53, 8], ⟨167, true, (235961/1000000)⟩⟩]
def state94 : List Endpoint := [⟨167, true, (235961/1000000)⟩, ⟨367, true, (14781/125000)⟩, ⟨17, true, (7933/62500)⟩, ⟨137, false, (520153/1000000)⟩, ⟨146, false, (80299/200000)⟩, ⟨67, false, (321017/1000000)⟩, ⟨347, false, (24297/62500)⟩, ⟨179, true, (14597/100000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 6,9, true⟩, [35, 85, 89, 63, 25, 52], ⟨679, true, (29071/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [78, 56, 57, 25, 49, 21, 100], ⟨67, true, (111009/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 87, 88, 58, 73, 42, 41], ⟨137, true, (450397/1000000)⟩⟩, ⟨.polynomial 108, [60, 104, 25], ⟨45, true, (357843/1000000)⟩⟩, ⟨.polynomial 67, [105, 2, 91], ⟨56, true, (204009/500000)⟩⟩, ⟨.polynomial 154, [73, 71, 6], ⟨237, true, (41181/125000)⟩⟩, ⟨.polynomial 2, [103, 102, 23], ⟨245, true, (221509/500000)⟩⟩, ⟨.polynomial 136, [104, 74, 34], ⟨124, true, (669037/1000000)⟩⟩]
def state95 : List Endpoint := [⟨124, true, (669037/1000000)⟩, ⟨245, true, (221509/500000)⟩, ⟨237, true, (41181/125000)⟩, ⟨56, true, (204009/500000)⟩, ⟨45, true, (357843/1000000)⟩, ⟨137, true, (450397/1000000)⟩, ⟨67, true, (111009/500000)⟩, ⟨679, true, (29071/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨124, true, (669037/1000000)⟩, ⟨245, true, (221509/500000)⟩, ⟨237, true, (41181/125000)⟩, ⟨56, true, (204009/500000)⟩, ⟨45, true, (357843/1000000)⟩, ⟨137, true, (450397/1000000)⟩, ⟨679, true, (29071/200000)⟩, ⟨167, true, (235961/1000000)⟩, ⟨367, true, (14781/125000)⟩, ⟨17, true, (7933/62500)⟩, ⟨137, false, (520153/1000000)⟩, ⟨146, false, (80299/200000)⟩, ⟨67, false, (321017/1000000)⟩, ⟨347, false, (24297/62500)⟩, ⟨179, true, (14597/100000)⟩, ⟨169, true, (52393/200000)⟩, ⟨568, false, (448533/1000000)⟩, ⟨156, false, (133483/250000)⟩, ⟨456, false, (35561/125000)⟩, ⟨346, false, (256943/1000000)⟩, ⟨347, true, (141701/500000)⟩, ⟨689, false, (97813/250000)⟩, ⟨269, false, (3399/12500)⟩, ⟨246, false, (24503/200000)⟩, ⟨16, true, (7621/62500)⟩, ⟨178, false, (6576/15625)⟩, ⟨457, true, (54571/500000)⟩, ⟨78, false, (25217/50000)⟩, ⟨157, true, (10611/100000)⟩, ⟨469, true, (237403/500000)⟩, ⟨467, true, (43513/200000)⟩, ⟨146, true, (86469/250000)⟩, ⟨368, true, (79/625)⟩, ⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨489, true, (399319/1000000)⟩, ⟨489, false, (510319/1000000)⟩, ⟨468, true, (205353/1000000)⟩, ⟨359, true, (446667/1000000)⟩, ⟨248, true, (117443/500000)⟩, ⟨239, true, (226781/500000)⟩, ⟨379, true, (92591/500000)⟩, ⟨168, true, (79331/500000)⟩, ⟨346, true, (49537/250000)⟩, ⟨46, true, (119391/500000)⟩, ⟨357, true, (33697/200000)⟩, ⟨269, true, (48481/200000)⟩, ⟨267, true, (93043/1000000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨129, false, (229648988471/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 49, 52, 55, 59, 62, 66, 68, 70, 73, 74, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 69, [66, 47, 30], ⟨247, true, (50451/125000)⟩⟩, ⟨.polynomial 137, [67, 47, 30], ⟨249, true, (810211/1000000)⟩⟩, ⟨.polynomial 70, [54, 1, 60], ⟨279, false, (171559/500000)⟩⟩, ⟨.polynomial 109, [46, 66, 34], ⟨134, true, (19907/31250)⟩⟩, ⟨.polynomial 4, [24, 45, 62], ⟨349, true, (35099/62500)⟩⟩, ⟨.polynomial 172, [50, 10, 33], ⟨135, true, (11328/15625)⟩⟩, ⟨.polynomial 138, [16, 69, 14], ⟨167, false, (61781/200000)⟩⟩, ⟨.polynomial 73, [70, 39, 49], ⟨138, true, (189031/500000)⟩⟩]
def state96 : List Endpoint := [⟨138, true, (189031/500000)⟩, ⟨167, false, (61781/200000)⟩, ⟨135, true, (11328/15625)⟩, ⟨349, true, (35099/62500)⟩, ⟨134, true, (19907/31250)⟩, ⟨279, false, (171559/500000)⟩, ⟨249, true, (810211/1000000)⟩, ⟨247, true, (50451/125000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 74, [71, 70, 23], ⟨139, true, (89593/200000)⟩⟩, ⟨.polynomial 75, [35, 68, 37], ⟨145, true, (77063/250000)⟩⟩, ⟨.polynomial 76, [69, 68, 24], ⟨149, true, (33197/100000)⟩⟩, ⟨.polynomial 125, [39, 67, 18], ⟨156, true, (435071/1000000)⟩⟩, ⟨.polynomial 78, [68, 67, 18], ⟨569, true, (66271/200000)⟩⟩, ⟨.polynomial 81, [77, 4, 8, 5, 46], ⟨389, true, (73/200)⟩⟩, ⟨.polynomial 126, [8, 22, 59, 77, 24], ⟨356, true, (97469/500000)⟩⟩, ⟨.polynomial 173, [68, 33, 19, 81, 16], ⟨46, false, (86341/250000)⟩⟩]
def state97 : List Endpoint := [⟨46, false, (86341/250000)⟩, ⟨356, true, (97469/500000)⟩, ⟨389, true, (73/200)⟩, ⟨569, true, (66271/200000)⟩, ⟨156, true, (435071/1000000)⟩, ⟨149, true, (33197/100000)⟩, ⟨145, true, (77063/250000)⟩, ⟨139, true, (89593/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 155, [17, 45, 82, 76, 68], ⟨456, true, (52159/200000)⟩⟩, ⟨.polynomial 174, [40, 66, 69, 28, 46], ⟨124, false, (205237/250000)⟩⟩, ⟨.polynomial 14, [18, 53, 57, 7, 70], ⟨148, true, (6422/15625)⟩⟩, ⟨.polynomial 19, [90, 8, 88, 19, 70], ⟨14, true, (101343/500000)⟩⟩, ⟨.polynomial 157, [0, 62, 44, 1, 31], ⟨18, true, (102461/500000)⟩⟩, ⟨.polynomial 175, [84, 10, 12, 52, 54], ⟨169, true, (133521/500000)⟩⟩, ⟨.polynomial 113, [66, 87, 25, 88, 40], ⟨26, true, (2643/12500)⟩⟩, ⟨.polynomial 176, [26, 86, 47, 8, 40], ⟨36, true, (115587/1000000)⟩⟩]
def state98 : List Endpoint := [⟨36, true, (115587/1000000)⟩, ⟨26, true, (2643/12500)⟩, ⟨169, true, (133521/500000)⟩, ⟨18, true, (102461/500000)⟩, ⟨14, true, (101343/500000)⟩, ⟨148, true, (6422/15625)⟩, ⟨124, false, (205237/250000)⟩, ⟨456, true, (52159/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 158, [27, 61, 92, 7, 40], ⟨46, true, (240877/1000000)⟩⟩, ⟨.polynomial 158, [28, 62, 93, 8, 9], ⟨568, true, (156417/500000)⟩⟩, ⟨.polynomial 177, [50, 63, 94, 57, 10], ⟨168, true, (4141/25000)⟩⟩, ⟨.polynomial 178, [2, 5, 51, 56, 38], ⟨69, true, (76103/250000)⟩⟩, ⟨.polynomial 128, [94, 13, 93, 71, 46], ⟨236, true, (128501/1000000)⟩⟩, ⟨.polynomial 129, [95, 17, 94, 60, 47], ⟨126, true, (255293/1000000)⟩⟩, ⟨.polynomial 159, [96, 86, 95, 60, 48], ⟨267, true, (25381/250000)⟩⟩, ⟨.polynomial 141, [97, 5, 96, 68, 49], ⟨268, true, (42349/250000)⟩⟩]
def state99 : List Endpoint := [⟨268, true, (42349/250000)⟩, ⟨267, true, (25381/250000)⟩, ⟨126, true, (255293/1000000)⟩, ⟨236, true, (128501/1000000)⟩, ⟨69, true, (76103/250000)⟩, ⟨168, true, (4141/25000)⟩, ⟨568, true, (156417/500000)⟩, ⟨46, true, (240877/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 85, [98, 19, 97, 61, 50], ⟨269, true, (16471/62500)⟩⟩, ⟨.polynomial 85, [99, 20, 98, 62, 55], ⟨456, true, (275717/1000000)⟩⟩, ⟨.polynomial 85, [56, 52, 99, 63, 100], ⟨569, false, (357001/1000000)⟩⟩, ⟨.polynomial 85, [57, 53, 101, 22, 100], ⟨469, false, (125113/250000)⟩⟩, ⟨.polynomial 179, [102, 42, 5, 65, 58], ⟨467, true, (113493/500000)⟩⟩, ⟨.polynomial 180, [102, 43, 4, 93, 2], ⟨267, true, (106517/1000000)⟩⟩, ⟨.polynomial 181, [101, 1, 46, 69, 31], ⟨346, true, (200737/1000000)⟩⟩, ⟨.polynomial 182, [0, 12, 102, 76, 50], ⟨368, true, (65191/500000)⟩⟩]
def state100 : List Endpoint := [⟨368, true, (65191/500000)⟩, ⟨346, true, (200737/1000000)⟩, ⟨267, true, (106517/1000000)⟩, ⟨467, true, (113493/500000)⟩, ⟨469, false, (125113/250000)⟩, ⟨569, false, (357001/1000000)⟩, ⟨456, true, (275717/1000000)⟩, ⟨269, true, (16471/62500)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨368, true, (65191/500000)⟩, ⟨267, true, (106517/1000000)⟩, ⟨469, false, (125113/250000)⟩, ⟨569, false, (357001/1000000)⟩, ⟨456, true, (275717/1000000)⟩, ⟨269, true, (16471/62500)⟩, ⟨268, true, (42349/250000)⟩, ⟨126, true, (255293/1000000)⟩, ⟨236, true, (128501/1000000)⟩, ⟨69, true, (76103/250000)⟩, ⟨168, true, (4141/25000)⟩, ⟨36, true, (115587/1000000)⟩, ⟨26, true, (2643/12500)⟩, ⟨18, true, (102461/500000)⟩, ⟨14, true, (101343/500000)⟩, ⟨148, true, (6422/15625)⟩, ⟨124, false, (205237/250000)⟩, ⟨46, false, (86341/250000)⟩, ⟨356, true, (97469/500000)⟩, ⟨389, true, (73/200)⟩, ⟨156, true, (435071/1000000)⟩, ⟨149, true, (33197/100000)⟩, ⟨145, true, (77063/250000)⟩, ⟨139, true, (89593/200000)⟩, ⟨167, false, (61781/200000)⟩, ⟨135, true, (11328/15625)⟩, ⟨134, true, (19907/31250)⟩, ⟨279, false, (171559/500000)⟩, ⟨249, true, (810211/1000000)⟩, ⟨247, true, (50451/125000)⟩, ⟨124, true, (669037/1000000)⟩, ⟨245, true, (221509/500000)⟩, ⟨237, true, (41181/125000)⟩, ⟨137, true, (450397/1000000)⟩, ⟨679, true, (29071/200000)⟩, ⟨17, true, (7933/62500)⟩, ⟨146, false, (80299/200000)⟩, ⟨67, false, (321017/1000000)⟩, ⟨347, false, (24297/62500)⟩, ⟨456, false, (35561/125000)⟩, ⟨346, false, (256943/1000000)⟩, ⟨689, false, (97813/250000)⟩, ⟨269, false, (3399/12500)⟩, ⟨178, false, (6576/15625)⟩, ⟨78, false, (25217/50000)⟩, ⟨469, true, (237403/500000)⟩, ⟨146, true, (86469/250000)⟩, ⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨489, true, (399319/1000000)⟩, ⟨489, false, (510319/1000000)⟩, ⟨468, true, (205353/1000000)⟩, ⟨359, true, (446667/1000000)⟩, ⟨248, true, (117443/500000)⟩, ⟨239, true, (226781/500000)⟩, ⟨379, true, (92591/500000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨149, false, (214853386863/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 45, 46, 49, 51, 52, 53, 58, 59, 61, 62, 65, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 160, [68, 45, 67, 46, 40], ⟨169, true, (74261/250000)⟩⟩, ⟨.polynomial 183, [1, 46, 68, 52, 42], ⟨346, true, (207037/1000000)⟩⟩, ⟨.polynomial 184, [6, 12, 53, 22, 38], ⟨568, true, (13451/40000)⟩⟩, ⟨.polynomial 185, [54, 2, 48, 13, 39], ⟨689, true, (173907/500000)⟩⟩, ⟨.polynomial 185, [40, 45, 55, 3, 49], ⟨168, false, (202371/1000000)⟩⟩, ⟨.polynomial 186, [25, 39, 67, 4, 8], ⟨167, true, (127261/500000)⟩⟩, ⟨.polynomial 187, [81, 0, 41, 68, 43], ⟨157, true, (110507/1000000)⟩⟩, ⟨.polynomial 161, [39, 71, 36, 62, 34], ⟨347, true, (307123/1000000)⟩⟩]
def state101 : List Endpoint := [⟨347, true, (307123/1000000)⟩, ⟨157, true, (110507/1000000)⟩, ⟨167, true, (127261/500000)⟩, ⟨168, false, (202371/1000000)⟩, ⟨689, true, (173907/500000)⟩, ⟨568, true, (13451/40000)⟩, ⟨346, true, (207037/1000000)⟩, ⟨169, true, (74261/250000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 114, [41, 72, 63, 73, 46], ⟨179, true, (152047/1000000)⟩⟩, ⟨.polynomial 188, [2, 43, 71, 0, 33], ⟨579, true, (48887/500000)⟩⟩, ⟨.polynomial 189, [23, 61, 83, 25, 5], ⟨48, true, (396821/1000000)⟩⟩, ⟨.polynomial 190, [65, 60, 39, 30, 69], ⟨349, true, (282693/500000)⟩⟩, ⟨.polynomial 191, [40, 11, 54, 69, 14], ⟨129, true, (247421/1000000)⟩⟩, ⟨.polynomial 192, [41, 9, 18, 62, 15], ⟨289, true, (12084/15625)⟩⟩, ⟨.polynomial 192, [72, 16, 19, 63, 42], ⟨689, false, (391063/1000000)⟩⟩, ⟨.polynomial 23, [43, 76, 1, 79, 65], ⟨279, true, (288591/1000000)⟩⟩]
def state102 : List Endpoint := [⟨279, true, (288591/1000000)⟩, ⟨689, false, (391063/1000000)⟩, ⟨289, true, (12084/15625)⟩, ⟨129, true, (247421/1000000)⟩, ⟨349, true, (282693/500000)⟩, ⟨48, true, (396821/1000000)⟩, ⟨579, true, (48887/500000)⟩, ⟨179, true, (152047/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 23, [44, 77, 2, 80, 43], ⟨489, true, (429221/1000000)⟩⟩, ⟨.polynomial 193, [22, 78, 1, 13, 75], ⟨679, true, (74037/500000)⟩⟩, ⟨.polynomial 194, [39, 0, 82, 17, 20], ⟨179, true, (153423/1000000)⟩⟩, ⟨.polynomial 195, [40, 15, 2, 18, 21], ⟨189, true, (485483/1000000)⟩⟩, ⟨.polynomial 196, [65, 81, 84, 16, 70], ⟨679, true, (149913/1000000)⟩⟩, ⟨.polynomial 197, [92, 95, 66, 97, 26, 35, 80], ⟨16, true, (63247/500000)⟩⟩, ⟨.polynomial 88, [75, 31, 5, 34, 50, 95, 80], ⟨46, true, (140863/500000)⟩⟩, ⟨.polynomial 162, [88, 34, 56, 0, 15, 1, 70], ⟨67, true, (253639/1000000)⟩⟩]
def state103 : List Endpoint := [⟨67, true, (253639/1000000)⟩, ⟨46, true, (140863/500000)⟩, ⟨16, true, (63247/500000)⟩, ⟨679, true, (149913/1000000)⟩, ⟨189, true, (485483/1000000)⟩, ⟨179, true, (153423/1000000)⟩, ⟨679, true, (74037/500000)⟩, ⟨489, true, (429221/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 89, [45, 35, 47, 1, 12, 2, 71], ⟨69, true, (339301/1000000)⟩⟩, ⟨.polynomial 90, [94, 0, 8, 36, 13, 98, 42], ⟨389, true, (387267/1000000)⟩⟩, ⟨.polynomial 198, [65, 70, 77, 101, 92, 2, 23], ⟨47, false, (299733/1000000)⟩⟩, ⟨.polynomial 199, [53, 100, 95, 16, 25, 40, 63], ⟨38, true, (69029/200000)⟩⟩, ⟨.polynomial 149, [6, 81, 101, 58, 41, 99, 88], ⟨168, true, (84751/500000)⟩⟩, ⟨.polynomial 149, [7, 82, 102, 59, 42, 100, 24], ⟨24, true, (548447/1000000)⟩⟩, ⟨.polynomial 200, [92, 58, 9, 61, 20, 101, 33], ⟨247, true, (211283/500000)⟩⟩, ⟨.polynomial 201, [92, 102, 14, 32, 95, 37, 73], ⟨478, true, (257877/1000000)⟩⟩]
def state104 : List Endpoint := [⟨478, true, (257877/1000000)⟩, ⟨247, true, (211283/500000)⟩, ⟨24, true, (548447/1000000)⟩, ⟨168, true, (84751/500000)⟩, ⟨38, true, (69029/200000)⟩, ⟨47, false, (299733/1000000)⟩, ⟨389, true, (387267/1000000)⟩, ⟨69, true, (339301/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨478, true, (257877/1000000)⟩, ⟨247, true, (211283/500000)⟩, ⟨24, true, (548447/1000000)⟩, ⟨168, true, (84751/500000)⟩, ⟨38, true, (69029/200000)⟩, ⟨47, false, (299733/1000000)⟩, ⟨389, true, (387267/1000000)⟩, ⟨69, true, (339301/1000000)⟩, ⟨46, true, (140863/500000)⟩, ⟨679, true, (149913/1000000)⟩, ⟨189, true, (485483/1000000)⟩, ⟨179, true, (153423/1000000)⟩, ⟨489, true, (429221/1000000)⟩, ⟨279, true, (288591/1000000)⟩, ⟨689, false, (391063/1000000)⟩, ⟨129, true, (247421/1000000)⟩, ⟨349, true, (282693/500000)⟩, ⟨48, true, (396821/1000000)⟩, ⟨689, true, (173907/500000)⟩, ⟨568, true, (13451/40000)⟩, ⟨346, true, (207037/1000000)⟩, ⟨169, true, (74261/250000)⟩, ⟨267, true, (106517/1000000)⟩, ⟨469, false, (125113/250000)⟩, ⟨569, false, (357001/1000000)⟩, ⟨456, true, (275717/1000000)⟩, ⟨269, true, (16471/62500)⟩, ⟨268, true, (42349/250000)⟩, ⟨126, true, (255293/1000000)⟩, ⟨236, true, (128501/1000000)⟩, ⟨14, true, (101343/500000)⟩, ⟨124, false, (205237/250000)⟩, ⟨356, true, (97469/500000)⟩, ⟨156, true, (435071/1000000)⟩, ⟨149, true, (33197/100000)⟩, ⟨145, true, (77063/250000)⟩, ⟨139, true, (89593/200000)⟩, ⟨135, true, (11328/15625)⟩, ⟨134, true, (19907/31250)⟩, ⟨249, true, (810211/1000000)⟩, ⟨124, true, (669037/1000000)⟩, ⟨245, true, (221509/500000)⟩, ⟨146, false, (80299/200000)⟩, ⟨347, false, (24297/62500)⟩, ⟨456, false, (35561/125000)⟩, ⟨178, false, (6576/15625)⟩, ⟨78, false, (25217/50000)⟩, ⟨469, true, (237403/500000)⟩, ⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨468, true, (205353/1000000)⟩, ⟨359, true, (446667/1000000)⟩, ⟨248, true, (117443/500000)⟩, ⟨379, true, (92591/500000)⟩, ⟨158, false, (376901667539/500000000000)⟩, ⟨289, false, (421696750843/500000000000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 52, 53, 54, 55, 57, 58, 60, 62, 63, 68, 70, 71, 75, 76, 77, 79, 80, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 202, [50, 13, 18, 1, 12, 22, 23], ⟨278, true, (251729/500000)⟩⟩, ⟨.polynomial 203, [3, 65, 31, 30, 72, 21, 32], ⟨36, true, (117309/1000000)⟩⟩, ⟨.polynomial 204, [43, 65, 68, 18, 69, 53, 46], ⟨239, true, (475667/1000000)⟩⟩, ⟨.polynomial 94, [74, 50, 18, 11, 73, 70, 45], ⟨29, true, (19071/62500)⟩⟩, ⟨.polynomial 205, [75, 65, 74, 5, 0, 66, 9], ⟨129, true, (63661/250000)⟩⟩, ⟨.polynomial 206, [73, 66, 11, 6, 2, 5, 60], ⟨347, true, (10929/31250)⟩⟩, ⟨.polynomial 207, [71, 66, 18, 43, 12, 41, 60], ⟨349, true, (291327/500000)⟩⟩, ⟨.polynomial 208, [50, 31, 68, 39, 0, 66, 32], ⟨379, false, (241077/1000000)⟩⟩]
def state105 : List Endpoint := [⟨379, false, (241077/1000000)⟩, ⟨349, true, (291327/500000)⟩, ⟨347, true, (10929/31250)⟩, ⟨129, true, (63661/250000)⟩, ⟨29, true, (19071/62500)⟩, ⟨239, true, (475667/1000000)⟩, ⟨36, true, (117309/1000000)⟩, ⟨278, true, (251729/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 209, [66, 33, 20, 67, 69, 27, 32], ⟨478, true, (271239/1000000)⟩⟩, ⟨.polynomial 210, [67, 42, 19, 68, 20, 28, 33], ⟨178, true, (384323/1000000)⟩⟩, ⟨.polynomial 211, [65, 52, 22, 38, 49, 13, 31], ⟨248, false, (308739/1000000)⟩⟩, ⟨.polynomial 211, [66, 53, 63, 32, 23, 39, 50], ⟨168, false, (196579/1000000)⟩⟩, ⟨.polynomial 212, [11, 33, 70, 40, 25, 15, 67], ⟨167, true, (263469/1000000)⟩⟩, ⟨.polynomial 213, [7, 16, 4, 77, 78, 0, 55], ⟨378, true, (271503/1000000)⟩⟩, ⟨.polynomial 37, [54, 83, 44, 41, 85, 64, 2], ⟨24, true, (23533/40000)⟩⟩, ⟨.polynomial 214, [86, 33, 10, 84, 85, 42, 3], ⟨29, true, (182579/500000)⟩⟩]
def state106 : List Endpoint := [⟨29, true, (182579/500000)⟩, ⟨24, true, (23533/40000)⟩, ⟨378, true, (271503/1000000)⟩, ⟨167, true, (263469/1000000)⟩, ⟨168, false, (196579/1000000)⟩, ⟨248, false, (308739/1000000)⟩, ⟨178, true, (384323/1000000)⟩, ⟨478, true, (271239/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨29, true, (182579/500000)⟩, ⟨24, true, (23533/40000)⟩, ⟨378, true, (271503/1000000)⟩, ⟨248, false, (308739/1000000)⟩, ⟨178, true, (384323/1000000)⟩, ⟨478, true, (271239/1000000)⟩, ⟨379, false, (241077/1000000)⟩, ⟨36, true, (117309/1000000)⟩, ⟨247, true, (211283/500000)⟩, ⟨38, true, (69029/200000)⟩, ⟨69, true, (339301/1000000)⟩, ⟨679, true, (149913/1000000)⟩, ⟨179, true, (153423/1000000)⟩, ⟨689, false, (391063/1000000)⟩, ⟨48, true, (396821/1000000)⟩, ⟨689, true, (173907/500000)⟩, ⟨469, false, (125113/250000)⟩, ⟨269, true, (16471/62500)⟩, ⟨268, true, (42349/250000)⟩, ⟨14, true, (101343/500000)⟩, ⟨149, true, (33197/100000)⟩, ⟨139, true, (89593/200000)⟩, ⟨134, true, (19907/31250)⟩, ⟨178, false, (6576/15625)⟩, ⟨78, false, (25217/50000)⟩, ⟨469, true, (237403/500000)⟩, ⟨134, false, (695819/1000000)⟩, ⟨13, true, (3377/25000)⟩, ⟨248, true, (117443/500000)⟩, ⟨379, true, (92591/500000)⟩, ⟨249, false, (419862620587/500000000000)⟩, ⟨24, false, (10231194777/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 5, 6, 7, 8, 14, 17, 20, 23, 25, 27, 30, 33, 34, 39, 42, 43, 46, 50, 52, 54, 61, 62, 63, 64, 65, 68, 69, 72, 73, 74, 77, 79, 81, 85] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 215, [35, 10, 14, 34, 9, 25, 13], ⟨34, true, (297057/500000)⟩⟩, ⟨.polynomial 216, [9, 16, 6, 18, 29, 12, 17], ⟨278, true, (506877/1000000)⟩⟩, ⟨.polynomial 217, [32, 26, 3, 34, 2, 7, 0], ⟨49, false, (33261/62500)⟩⟩, ⟨.polynomial 218, [29, 27, 22, 5, 30, 8, 7], ⟨34, false, (674591/1000000)⟩⟩, ⟨.polynomial 219, [26, 36, 24, 6, 25, 9, 27], ⟨349, true, (643627/1000000)⟩⟩, ⟨.polynomial 150, [4, 17, 24, 34, 32, 38, 31], ⟨79, true, (202993/1000000)⟩⟩, ⟨.polynomial 38, [5, 38, 41, 0, 15, 39, 12], ⟨48, true, (88129/200000)⟩⟩, ⟨.polynomial 220, [38, 0, 10], ⟨28, false, (522891/1000000)⟩⟩]
def state107 : List Endpoint := [⟨28, false, (522891/1000000)⟩, ⟨48, true, (88129/200000)⟩, ⟨79, true, (202993/1000000)⟩, ⟨349, true, (643627/1000000)⟩, ⟨34, false, (674591/1000000)⟩, ⟨49, false, (33261/62500)⟩, ⟨278, true, (506877/1000000)⟩, ⟨34, true, (297057/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨28, false, (522891/1000000)⟩, ⟨349, true, (643627/1000000)⟩, ⟨34, false, (674591/1000000)⟩, ⟨49, false, (33261/62500)⟩, ⟨29, true, (182579/500000)⟩, ⟨36, true, (117309/1000000)⟩, ⟨269, true, (16471/62500)⟩, ⟨268, true, (42349/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 3, 4, 5, 8, 15, 25, 26, 42, 44] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 133, [0, 9, 7], ⟨26, false, (52099/200000)⟩⟩, ⟨.polynomial 221, [0, 5, 7], ⟨69, true, (368199/1000000)⟩⟩, ⟨.polynomial 222, [4, 5, 3], ⟨39, false, (28157/50000)⟩⟩, ⟨.polynomial 102, [0, 1, 11], ⟨36, false, (101941/1000000)⟩⟩]
def state108 : List Endpoint := [⟨36, false, (101941/1000000)⟩, ⟨39, false, (28157/50000)⟩, ⟨69, true, (368199/1000000)⟩, ⟨26, false, (52099/200000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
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
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  exact false_of_endpoints (index := areaIndex (0,3,6))
    (l := 9) (u := 0) (low := (117309/1000000)) (high := (101941/1000000))
    hstate108 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(7818/15625),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨5,(650291/1000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmppmmmmh.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmmhh
