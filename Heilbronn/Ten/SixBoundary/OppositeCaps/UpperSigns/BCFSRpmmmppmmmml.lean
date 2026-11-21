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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmm

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmml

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

def splitBox : Box := [((31/251),(31657/55000)), ((31/251),(106147/200000)), ((93853/200000),(220/251)), ((23343/55000),(220/251)), ((446607/1000000),(220/251)), ((23343/55000),(220/251)), ((56653/200000),(36681/50000)), ((31/251),(237349/500000)), ((131037/500000),(7818/15625)), ((258709/500000),(220/251)), ((325077/500000),1), ((31/251),(136937/250000)), ((31/251),(127613/250000)), ((367693/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-689316715559/6902500000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((745780739853/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((69945284909/1375000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-194059613/1575025000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-982215239973/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-8225523787821/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2675798801287/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((5513943/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21819480767/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21819480767/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (22151075863/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((22151075863/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10505929807/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10505929807/12600200000))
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
    cap_seed hs (2,7,9) true (1477943/3921875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((1477943/3921875))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (28716958931/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((28716958931/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (6243876677381/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((6243876677381/13805000000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (309386209821/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((309386209821/550000000000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (35902047/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((35902047/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (115819827/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((115819827/251000000))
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
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (192878049329/862812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-192878049329/862812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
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
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,2,7,8⟩
def clause : Clause := [[(-1,[12, 178]), (-1,[17, 128]), (1,[18, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.2
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    signed_clause hs C102.terms (by simpa [C102.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [55, 45, 37], ⟨349, true, (81909/200000)⟩⟩, ⟨.polynomial 1, [97, 85, 94, 91, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [97, 63, 95, 68, 16], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [94, 69, 0, 70, 29], ⟨289, true, (73633/250000)⟩⟩, ⟨.polynomial 4, [77, 70, 76, 71, 13], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [74, 68, 71, 70, 20], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [96, 60, 93, 63, 28], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 7, [95, 61, 94, 62, 29], ⟨378, true, (52611/500000)⟩⟩]
def state0 : List Endpoint := [⟨378, true, (52611/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨289, true, (73633/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (81909/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 7, 94, 62, 30], ⟨389, true, (3341/20000)⟩⟩, ⟨.polynomial 9, [62, 55, 61, 60, 14], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [5, 46, 76, 64, 18], ⟨248, true, (111953/1000000)⟩⟩, ⟨.polynomial 11, [101, 75, 93, 86, 36], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [102, 45, 96, 64, 19], ⟨59, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [106, 52, 91, 83, 24], ⟨14, true, (125291/1000000)⟩⟩, ⟨.polynomial 14, [12, 47, 92, 67, 19], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [83, 42, 73, 52, 25], ⟨478, true, (68853/500000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (68853/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (125291/1000000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (111953/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨389, true, (3341/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 55, 94, 82, 34], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [83, 44, 13, 54, 19], ⟨279, true, (8171/62500)⟩⟩, ⟨.polynomial 18, [10, 5, 45, 108, 9, 100, 35], ⟨379, true, (20751/200000)⟩⟩, ⟨.polynomial 19, [58, 111, 2, 104, 85, 100, 33], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 20, [9, 0, 56, 112, 86, 96, 29], ⟨46, true, (117933/1000000)⟩⟩, ⟨.polynomial 21, [102, 14, 97, 74, 100, 11, 42], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 22, [11, 68, 58, 96, 88, 69, 31], ⟨346, true, (57559/500000)⟩⟩, ⟨.polynomial 23, [94, 69, 88, 22, 92, 75, 39], ⟨456, true, (119499/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (119499/1000000)⟩, ⟨346, true, (57559/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨69, true, (719/6250)⟩, ⟨379, true, (20751/200000)⟩, ⟨279, true, (8171/62500)⟩, ⟨129, true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 5, 84, 23, 92, 70, 40], ⟨467, true, (19571/200000)⟩⟩, ⟨.polynomial 25, [119, 65, 89, 11, 107, 95, 29], ⟨27, true, (133899/1000000)⟩⟩, ⟨.polynomial 26, [116, 66, 11, 81, 24, 69, 33], ⟨47, true, (56197/500000)⟩⟩, ⟨.polynomial 27, [117, 66, 12, 26, 25, 68, 34], ⟨49, true, (5651/20000)⟩⟩, ⟨.polynomial 28, [20, 61, 55, 81, 19, 62, 29], ⟨379, true, (21413/200000)⟩⟩, ⟨.polynomial 29, [19, 107, 112, 77, 118, 62, 50], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 30, [96, 106, 2, 89, 27, 68, 56], ⟨689, true, (2274/15625)⟩⟩, ⟨.polynomial 31, [101, 58, 70, 89, 14, 15, 44], ⟨178, true, (30263/200000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (30263/200000)⟩, ⟨689, true, (2274/15625)⟩, ⟨169, true, (7037/62500)⟩, ⟨379, true, (21413/200000)⟩, ⟨49, true, (5651/20000)⟩, ⟨47, true, (56197/500000)⟩, ⟨27, true, (133899/1000000)⟩, ⟨467, true, (19571/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [122, 60, 17, 3, 30, 62, 39], ⟨79, true, (98063/1000000)⟩⟩, ⟨.polynomial 33, [103, 60, 95, 70, 22, 61, 43], ⟨148, true, (201221/1000000)⟩⟩, ⟨.polynomial 34, [87, 61, 83, 64, 27, 62, 35], ⟨379, true, (1511/12500)⟩⟩, ⟨.polynomial 35, [127, 14, 104], ⟨24, true, (303933/1000000)⟩⟩, ⟨.polynomial 36, [10, 118, 100], ⟨25, true, (319899/1000000)⟩⟩, ⟨.polynomial 37, [10, 119, 80], ⟨45, true, (149197/500000)⟩⟩, ⟨.polynomial 38, [11, 5, 75], ⟨49, true, (303457/1000000)⟩⟩, ⟨.polynomial 39, [113, 104, 29], ⟨235, true, (317143/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (317143/1000000)⟩, ⟨49, true, (303457/1000000)⟩, ⟨45, true, (149197/500000)⟩, ⟨25, true, (319899/1000000)⟩, ⟨24, true, (303933/1000000)⟩, ⟨379, true, (1511/12500)⟩, ⟨148, true, (201221/1000000)⟩, ⟨79, true, (98063/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (317143/1000000)⟩, ⟨49, true, (303457/1000000)⟩, ⟨45, true, (149197/500000)⟩, ⟨25, true, (319899/1000000)⟩, ⟨24, true, (303933/1000000)⟩, ⟨379, true, (1511/12500)⟩, ⟨148, true, (201221/1000000)⟩, ⟨178, true, (30263/200000)⟩, ⟨689, true, (2274/15625)⟩, ⟨169, true, (7037/62500)⟩, ⟨47, true, (56197/500000)⟩, ⟨27, true, (133899/1000000)⟩, ⟨467, true, (19571/200000)⟩, ⟨456, true, (119499/1000000)⟩, ⟨346, true, (57559/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨279, true, (8171/62500)⟩, ⟨129, true, (55607/500000)⟩, ⟨478, true, (68853/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (125291/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (111953/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 104, 105, 106, 109, 110, 113, 114, 116, 117, 118, 120, 122, 123, 127, 129, 130, 132, 133, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84, 82, 13], ⟨245, true, (305499/1000000)⟩⟩, ⟨.polynomial 41, [85, 81, 13], ⟨247, true, (56771/200000)⟩⟩, ⟨.polynomial 42, [83, 19, 58], ⟨259, true, (4949/15625)⟩⟩, ⟨.polynomial 43, [25, 8, 59], ⟨359, true, (345023/1000000)⟩⟩, ⟨.polynomial 44, [76, 74, 19], ⟨138, true, (143033/500000)⟩⟩, ⟨.polynomial 45, [77, 74, 14], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 46, [25, 68, 60], ⟨489, true, (161853/500000)⟩⟩, ⟨.polynomial 47, [67, 64, 14], ⟨158, true, (67463/200000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (67463/200000)⟩, ⟨489, true, (161853/500000)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨359, true, (345023/1000000)⟩, ⟨259, true, (4949/15625)⟩, ⟨247, true, (56771/200000)⟩, ⟨245, true, (305499/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [28], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 49, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 50, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 95, 27, 108, 63, 57], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 96, 28, 109, 106, 98, 86], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [65, 94, 105, 24, 66, 55], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 95, 106, 25, 110, 14], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 94, 103, 112, 17, 14, 81], ⟨456, true, (160927/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (160927/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 95, 104, 113, 26, 14, 35], ⟨467, true, (72189/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 96, 105, 114, 18, 100, 10], ⟨469, true, (370229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 42, 111, 113, 108, 12, 77], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 6, 107, 114, 40, 95, 25], ⟨146, true, (93649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 7, 108, 115, 111, 91, 27], ⟨167, true, (133391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 88, 113, 31, 111, 84, 80], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [10, 80, 111, 114, 116, 47, 9], ⟨378, true, (143057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [66, 92, 49, 110, 101, 0, 77], ⟨678, true, (12469/100000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (12469/100000)⟩, ⟨378, true, (143057/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (133391/1000000)⟩, ⟨146, true, (93649/500000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (370229/1000000)⟩, ⟨467, true, (72189/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 8, 106, 108, 122, 45, 44], ⟨16, true, (99351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 9, 107, 109, 108, 22], ⟨269, true, (136229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 6, 98, 40, 125, 30, 124], ⟨26, true, (120207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 89, 32, 102, 18, 48, 117], ⟨17, true, (12417/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [62, 89, 100, 52, 17, 59], ⟨456, false, (428699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 89, 100, 14, 128, 32, 127], ⟨27, true, (6609/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [63, 45, 17, 102, 35, 8, 84], ⟨679, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 12, 100, 103, 104, 27], ⟨356, true, (70021/500000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (6609/40000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨269, true, (136229/1000000)⟩, ⟨16, true, (99351/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (6609/40000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨269, true, (136229/1000000)⟩, ⟨16, true, (99351/1000000)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (133391/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (370229/1000000)⟩, ⟨467, true, (72189/500000)⟩, ⟨456, true, (160927/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, true, (67463/200000)⟩, ⟨489, true, (161853/500000)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨45, true, (149197/500000)⟩, ⟨379, true, (1511/12500)⟩, ⟨148, true, (201221/1000000)⟩, ⟨689, true, (2274/15625)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨248, true, (111953/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 34, 37, 38, 40, 47, 48, 50, 52, 55, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 127, 128, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [39, 11, 72, 73, 75, 26, 21], ⟨468, true, (138681/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [40, 12, 73, 74, 34, 21, 61], ⟨568, true, (21153/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 67, 69, 72, 31, 93, 9], ⟨67, true, (6569/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [37, 62, 64, 65, 77, 26, 25], ⟨137, true, (171259/500000)⟩⟩, ⟨.polynomial 51, [97, 56], ⟨58, true, (391489/1000000)⟩⟩, ⟨.polynomial 52, [10, 34, 89], ⟨24, true, (16557/50000)⟩⟩, ⟨.polynomial 53, [8, 96, 87], ⟨25, true, (14049/40000)⟩⟩, ⟨.polynomial 54, [12, 95, 86], ⟨28, true, (306207/1000000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (306207/1000000)⟩, ⟨25, true, (14049/40000)⟩, ⟨24, true, (16557/50000)⟩, ⟨58, true, (391489/1000000)⟩, ⟨137, true, (171259/500000)⟩, ⟨67, true, (6569/50000)⟩, ⟨568, true, (21153/125000)⟩, ⟨468, true, (138681/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [100, 96, 25], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 56, [99, 6, 72], ⟨56, true, (15869/50000)⟩⟩, ⟨.polynomial 57, [97, 92, 10], ⟨235, true, (163021/500000)⟩⟩, ⟨.polynomial 58, [98, 17, 83], ⟨239, true, (322229/1000000)⟩⟩, ⟨.polynomial 59, [96, 94, 26], ⟨245, true, (346927/1000000)⟩⟩, ⟨.polynomial 60, [97, 93, 26], ⟨247, true, (165189/500000)⟩⟩, ⟨.polynomial 61, [96, 93, 12], ⟨258, true, (44403/125000)⟩⟩, ⟨.polynomial 62, [95, 94, 23], ⟨278, true, (31069/100000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (31069/100000)⟩, ⟨258, true, (44403/125000)⟩, ⟨247, true, (165189/500000)⟩, ⟨245, true, (346927/1000000)⟩, ⟨239, true, (322229/1000000)⟩, ⟨235, true, (163021/500000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [95, 22, 43], ⟨289, true, (74953/200000)⟩⟩, ⟨.polynomial 64, [32, 42, 78], ⟨359, true, (87541/250000)⟩⟩, ⟨.polynomial 65, [91, 35, 46], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 66, [92, 91, 30], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 67, [87, 86, 29], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 68, [86, 84, 31], ⟨156, true, (319391/1000000)⟩⟩, ⟨.polynomial 69, [85, 83, 23], ⟨569, true, (71833/250000)⟩⟩, ⟨.polynomial 1, [118, 54, 117, 116, 80], ⟨13, true, (108073/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (108073/1000000)⟩, ⟨569, true, (71833/250000)⟩, ⟨156, true, (319391/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨289, true, (74953/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [18, 54, 118, 107, 71], ⟨29, true, (115653/1000000)⟩⟩, ⟨.polynomial 4, [111, 108, 13, 57, 67], ⟨234, true, (57397/500000)⟩⟩, ⟨.polynomial 70, [104, 7, 101, 100, 45], ⟨358, true, (71407/500000)⟩⟩, ⟨.polynomial 9, [101, 99, 9, 100, 66], ⟨356, true, (28147/200000)⟩⟩, ⟨.polynomial 71, [2, 97, 15, 103, 46], ⟨248, true, (70163/500000)⟩⟩, ⟨.polynomial 72, [106, 98, 104, 100, 47], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 11, [123, 111, 120, 19, 87], ⟨357, true, (137483/1000000)⟩⟩, ⟨.polynomial 73, [105, 100, 4, 102, 66], ⟨345, true, (124369/1000000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (70163/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨234, true, (57397/500000)⟩, ⟨29, true, (115653/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [126, 11, 121, 117, 76], ⟨14, true, (32439/250000)⟩⟩, ⟨.polynomial 14, [9, 97, 122, 107, 72], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 74, [118, 11, 116, 46, 37], ⟨269, true, (17831/125000)⟩⟩, ⟨.polynomial 15, [21, 94, 19, 101, 78], ⟨478, true, (79103/500000)⟩⟩, ⟨.polynomial 16, [11, 15, 125, 119, 86], ⟨129, true, (23759/200000)⟩⟩, ⟨.polynomial 17, [120, 96, 20, 103, 73], ⟨279, true, (141347/1000000)⟩⟩, ⟨.polynomial 19, [17, 43, 1, 67, 121, 45, 85], ⟨69, true, (2727/20000)⟩⟩, ⟨.polynomial 20, [10, 0, 60, 44, 122, 127, 81], ⟨46, true, (6993/50000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (6993/50000)⟩, ⟨69, true, (2727/20000)⟩, ⟨279, true, (141347/1000000)⟩, ⟨129, true, (23759/200000)⟩, ⟨478, true, (79103/500000)⟩, ⟨269, true, (17831/125000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨46, true, (6993/50000)⟩, ⟨279, true, (141347/1000000)⟩, ⟨478, true, (79103/500000)⟩, ⟨269, true, (17831/125000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (70163/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (319391/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨258, true, (44403/125000)⟩, ⟨247, true, (165189/500000)⟩, ⟨245, true, (346927/1000000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨28, true, (306207/1000000)⟩, ⟨25, true, (14049/40000)⟩, ⟨58, true, (391489/1000000)⟩, ⟨137, true, (171259/500000)⟩, ⟨468, true, (138681/1000000)⟩, ⟨27, true, (6609/40000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨16, true, (99351/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (370229/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨489, true, (161853/500000)⟩, ⟨45, true, (149197/500000)⟩, ⟨379, true, (1511/12500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 33, 35, 36, 39, 42, 44, 45, 47, 49, 51, 52, 56, 57, 58, 59, 61, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [68, 92, 15, 21, 17, 31, 48], ⟨69, true, (87141/500000)⟩⟩, ⟨.polynomial 76, [79, 31, 5, 89, 13, 84, 60], ⟨126, true, (29529/250000)⟩⟩, ⟨.polynomial 77, [75, 90, 13, 87, 81, 85, 39], ⟨268, true, (99933/1000000)⟩⟩, ⟨.polynomial 78, [81, 26, 7, 90, 15, 21, 62], ⟨128, true, (297721/1000000)⟩⟩, ⟨.polynomial 22, [13, 80, 43, 92, 88, 40, 54], ⟨346, true, (142721/1000000)⟩⟩, ⟨.polynomial 26, [98, 76, 9, 85, 17, 79, 53], ⟨47, true, (4507/40000)⟩⟩, ⟨.polynomial 79, [79, 32, 17, 77, 85, 75, 43], ⟨178, true, (175767/1000000)⟩⟩, ⟨.polynomial 80, [13, 96, 47, 43, 100, 34, 67], ⟨568, true, (21303/125000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (21303/125000)⟩, ⟨178, true, (175767/1000000)⟩, ⟨47, true, (4507/40000)⟩, ⟨346, true, (142721/1000000)⟩, ⟨128, true, (297721/1000000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨126, true, (29529/250000)⟩, ⟨69, true, (87141/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [86, 97, 12, 44, 20, 0, 67], ⟨168, true, (27303/250000)⟩⟩, ⟨.polynomial 82, [15, 0, 84, 45, 87, 36, 47], ⟨568, true, (99007/500000)⟩⟩, ⟨.polynomial 83, [18, 86, 26, 44, 89, 43, 48], ⟨689, true, (103889/500000)⟩⟩, ⟨.polynomial 32, [104, 43, 15, 52, 23, 77, 59], ⟨79, true, (59931/500000)⟩⟩, ⟨.polynomial 33, [98, 77, 8, 82, 21, 44, 63], ⟨148, true, (111089/500000)⟩⟩, ⟨.polynomial 34, [91, 78, 29, 79, 24, 45, 56], ⟨379, true, (131461/1000000)⟩⟩, ⟨.polynomial 35, [44, 14, 99], ⟨24, true, (353067/1000000)⟩⟩, ⟨.polynomial 84, [107, 14, 91], ⟨39, true, (180141/500000)⟩⟩]
def state15 : List Endpoint := [⟨39, true, (180141/500000)⟩, ⟨24, true, (353067/1000000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨148, true, (111089/500000)⟩, ⟨79, true, (59931/500000)⟩, ⟨689, true, (103889/500000)⟩, ⟨568, true, (99007/500000)⟩, ⟨168, true, (27303/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [10, 107, 90], ⟨45, true, (11947/40000)⟩⟩, ⟨.polynomial 38, [11, 5, 87], ⟨49, true, (325537/1000000)⟩⟩, ⟨.polynomial 39, [106, 101, 28], ⟨235, true, (65347/200000)⟩⟩, ⟨.polynomial 85, [107, 22, 95], ⟨239, true, (41081/125000)⟩⟩, ⟨.polynomial 86, [103, 17, 10], ⟨258, true, (390947/1000000)⟩⟩, ⟨.polynomial 87, [19, 18, 12], ⟨128, true, (327261/1000000)⟩⟩, ⟨.polynomial 88, [19, 25, 11], ⟨289, true, (450359/1000000)⟩⟩, ⟨.polynomial 89, [103, 9, 93], ⟨349, true, (224003/500000)⟩⟩]
def state16 : List Endpoint := [⟨349, true, (224003/500000)⟩, ⟨289, true, (450359/1000000)⟩, ⟨128, true, (327261/1000000)⟩, ⟨258, true, (390947/1000000)⟩, ⟨239, true, (41081/125000)⟩, ⟨235, true, (65347/200000)⟩, ⟨49, true, (325537/1000000)⟩, ⟨45, true, (11947/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [31, 10, 90], ⟨359, true, (45243/125000)⟩⟩, ⟨.polynomial 44, [102, 61, 16], ⟨138, true, (320281/1000000)⟩⟩, ⟨.polynomial 46, [28, 96, 91], ⟨489, true, (172103/500000)⟩⟩, ⟨.polynomial 48, [31], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 50, [34], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [93, 114, 29, 59, 51, 116, 108], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [93, 112, 121, 58, 123, 11], ⟨357, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [94, 113, 122, 59, 56, 10], ⟨578, true, (52729/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (52729/500000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨489, true, (172103/500000)⟩, ⟨138, true, (320281/1000000)⟩, ⟨359, true, (45243/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 29, 121, 62, 15, 52, 105], ⟨456, true, (85099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 30, 122, 63, 38, 119, 20], ⟨146, true, (19707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 31, 123, 64, 28, 53, 36], ⟨467, true, (157627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [96, 32, 124, 65, 17, 119, 8], ⟨469, true, (389351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 33, 125, 66, 24, 37, 101], ⟨679, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 47, 58, 129, 127, 52, 105], ⟨169, true, (184047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [96, 8, 127, 130, 67, 64, 31], ⟨167, true, (9511/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [96, 113, 130, 33, 129, 53, 107], ⟨179, true, (15181/125000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨167, true, (9511/62500)⟩, ⟨169, true, (184047/1000000)⟩, ⟨679, true, (2111/20000)⟩, ⟨469, true, (389351/1000000)⟩, ⟨467, true, (157627/1000000)⟩, ⟨146, true, (19707/100000)⟩, ⟨456, true, (85099/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨167, true, (9511/62500)⟩, ⟨169, true, (184047/1000000)⟩, ⟨679, true, (2111/20000)⟩, ⟨469, true, (389351/1000000)⟩, ⟨467, true, (157627/1000000)⟩, ⟨146, true, (19707/100000)⟩, ⟨456, true, (85099/500000)⟩, ⟨578, true, (52729/500000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨489, true, (172103/500000)⟩, ⟨138, true, (320281/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨349, true, (224003/500000)⟩, ⟨289, true, (450359/1000000)⟩, ⟨128, true, (327261/1000000)⟩, ⟨258, true, (390947/1000000)⟩, ⟨239, true, (41081/125000)⟩, ⟨39, true, (180141/500000)⟩, ⟨24, true, (353067/1000000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨148, true, (111089/500000)⟩, ⟨689, true, (103889/500000)⟩, ⟨568, true, (99007/500000)⟩, ⟨168, true, (27303/250000)⟩, ⟨346, true, (142721/1000000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (87141/500000)⟩, ⟨46, true, (6993/50000)⟩, ⟨478, true, (79103/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨248, true, (70163/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨156, true, (319391/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (14049/40000)⟩, ⟨137, true, (171259/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 29, 30, 31, 35, 37, 39, 40, 42, 44, 45, 46, 49, 50, 53, 55, 61, 62, 64, 66, 75, 77, 78, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 7, 85, 87, 96, 34, 33], ⟨16, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 7, 80, 29, 98, 23, 97], ⟨26, true, (25309/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 74, 25, 84, 14, 36, 94], ⟨17, true, (100479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 41, 82, 40, 48, 54], ⟨456, false, (416119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 75, 47, 13, 101, 46, 100], ⟨27, true, (194009/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 7, 83, 84, 85, 20], ⟨356, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 8, 84, 85, 87, 30, 19], ⟨468, true, (144269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 78, 80, 83, 38, 47, 6], ⟨67, true, (35389/250000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (35389/250000)⟩, ⟨468, true, (144269/1000000)⟩, ⟨356, true, (71161/500000)⟩, ⟨27, true, (194009/1000000)⟩, ⟨456, false, (416119/1000000)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (25309/200000)⟩, ⟨16, true, (99989/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 8, 80, 81, 1, 35, 33], ⟨678, true, (66267/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [58, 76, 81, 41, 95, 26], ⟨279, true, (9459/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 77, 78, 18, 105, 51, 31], ⟨37, true, (18249/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 78, 79, 19, 91, 25, 50], ⟨137, true, (46767/125000)⟩⟩, ⟨.polynomial 53, [7, 105, 96], ⟨25, true, (380009/1000000)⟩⟩, ⟨.polynomial 55, [107, 104, 23], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 56, [107, 6, 83], ⟨56, true, (81889/250000)⟩⟩, ⟨.polynomial 57, [105, 100, 9], ⟨235, true, (164161/500000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (164161/500000)⟩, ⟨56, true, (81889/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (380009/1000000)⟩, ⟨137, true, (46767/125000)⟩, ⟨37, true, (18249/50000)⟩, ⟨279, true, (9459/62500)⟩, ⟨678, true, (66267/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [103, 101, 23], ⟨245, true, (178099/500000)⟩⟩, ⟨.polynomial 60, [104, 100, 22], ⟨247, true, (343627/1000000)⟩⟩, ⟨.polynomial 62, [101, 47, 9], ⟨278, true, (325467/1000000)⟩⟩, ⟨.polynomial 64, [28, 42, 87], ⟨359, true, (181019/500000)⟩⟩, ⟨.polynomial 65, [99, 30, 47], ⟨138, true, (16183/50000)⟩⟩, ⟨.polynomial 66, [100, 99, 23], ⟨139, true, (370047/1000000)⟩⟩, ⟨.polynomial 67, [95, 94, 22], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 68, [94, 92, 24], ⟨156, true, (5284/15625)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (5284/15625)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (370047/1000000)⟩, ⟨138, true, (16183/50000)⟩, ⟨359, true, (181019/500000)⟩, ⟨278, true, (325467/1000000)⟩, ⟨247, true, (343627/1000000)⟩, ⟨245, true, (178099/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [93, 92, 27], ⟨569, true, (5831/20000)⟩⟩, ⟨.polynomial 1, [122, 58, 121, 120, 90], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [115, 112, 46, 62, 80], ⟨234, true, (31563/250000)⟩⟩, ⟨.polynomial 70, [62, 6, 108, 107, 73], ⟨358, true, (145347/1000000)⟩⟩, ⟨.polynomial 90, [109, 6, 44, 7, 74], ⟨389, true, (248843/1000000)⟩⟩, ⟨.polynomial 9, [109, 107, 9, 108, 81], ⟨356, true, (28467/200000)⟩⟩, ⟨.polynomial 71, [3, 105, 13, 111, 75], ⟨248, true, (73313/500000)⟩⟩, ⟨.polynomial 11, [126, 115, 124, 15, 96], ⟨357, true, (137791/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (137791/1000000)⟩, ⟨248, true, (73313/500000)⟩, ⟨356, true, (28467/200000)⟩, ⟨389, true, (248843/1000000)⟩, ⟨358, true, (145347/1000000)⟩, ⟨234, true, (31563/250000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (5831/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨357, true, (137791/1000000)⟩, ⟨248, true, (73313/500000)⟩, ⟨356, true, (28467/200000)⟩, ⟨389, true, (248843/1000000)⟩, ⟨358, true, (145347/1000000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (5831/20000)⟩, ⟨156, true, (5284/15625)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (370047/1000000)⟩, ⟨138, true, (16183/50000)⟩, ⟨359, true, (181019/500000)⟩, ⟨278, true, (325467/1000000)⟩, ⟨247, true, (343627/1000000)⟩, ⟨245, true, (178099/500000)⟩, ⟨56, true, (81889/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (380009/1000000)⟩, ⟨137, true, (46767/125000)⟩, ⟨37, true, (18249/50000)⟩, ⟨279, true, (9459/62500)⟩, ⟨468, true, (144269/1000000)⟩, ⟨27, true, (194009/1000000)⟩, ⟨456, false, (416119/1000000)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (25309/200000)⟩, ⟨16, true, (99989/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨169, true, (184047/1000000)⟩, ⟨469, true, (389351/1000000)⟩, ⟨146, true, (19707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨489, true, (172103/500000)⟩, ⟨128, true, (327261/1000000)⟩, ⟨258, true, (390947/1000000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨148, true, (111089/500000)⟩, ⟨568, true, (99007/500000)⟩, ⟨69, true, (87141/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 34, 36, 38, 42, 43, 45, 50, 51, 55, 56, 58, 62, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [75, 70, 4, 72, 44], ⟨345, true, (125211/1000000)⟩⟩, ⟨.polynomial 13, [92, 9, 88, 84, 52], ⟨14, true, (65179/500000)⟩⟩, ⟨.polynomial 14, [7, 67, 89, 77, 49], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 74, [85, 9, 83, 32, 26], ⟨269, true, (152177/1000000)⟩⟩, ⟨.polynomial 91, [26, 72, 28, 17, 56], ⟨47, true, (11623/100000)⟩⟩, ⟨.polynomial 15, [18, 67, 17, 72, 55], ⟨478, true, (82561/500000)⟩⟩, ⟨.polynomial 20, [7, 45, 39, 31, 87, 92, 55], ⟨46, true, (76243/500000)⟩⟩, ⟨.polynomial 75, [72, 96, 16, 22, 18, 33, 39], ⟨69, true, (94823/500000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (94823/500000)⟩, ⟨46, true, (76243/500000)⟩, ⟨478, true, (82561/500000)⟩, ⟨47, true, (11623/100000)⟩, ⟨269, true, (152177/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (65179/500000)⟩, ⟨345, true, (125211/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 76, [83, 33, 5, 93, 13, 88, 65], ⟨126, true, (61569/500000)⟩⟩, ⟨.polynomial 77, [79, 94, 13, 91, 85, 89, 50], ⟨268, true, (100703/1000000)⟩⟩, ⟨.polynomial 22, [11, 83, 43, 95, 91, 41, 59], ⟨346, true, (1853/12500)⟩⟩, ⟨.polynomial 92, [90, 44, 23, 80, 46, 78, 64], ⟨578, true, (14067/125000)⟩⟩, ⟨.polynomial 93, [88, 39, 45, 30, 15, 80, 60], ⟨178, true, (24469/125000)⟩⟩, ⟨.polynomial 81, [88, 99, 10, 44, 18, 51, 70], ⟨168, true, (113039/1000000)⟩⟩, ⟨.polynomial 82, [13, 0, 86, 45, 89, 35, 56], ⟨568, true, (51373/250000)⟩⟩, ⟨.polynomial 83, [52, 88, 25, 44, 91, 43, 57], ⟨689, true, (227179/1000000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (227179/1000000)⟩, ⟨568, true, (51373/250000)⟩, ⟨168, true, (113039/1000000)⟩, ⟨178, true, (24469/125000)⟩, ⟨578, true, (14067/125000)⟩, ⟨346, true, (1853/12500)⟩, ⟨268, true, (100703/1000000)⟩, ⟨126, true, (61569/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [106, 43, 13, 52, 21, 79, 48], ⟨79, true, (123969/1000000)⟩⟩, ⟨.polynomial 33, [100, 79, 51, 84, 18, 44, 67], ⟨148, true, (232757/1000000)⟩⟩, ⟨.polynomial 34, [93, 80, 28, 81, 22, 45, 62], ⟨379, true, (13379/100000)⟩⟩, ⟨.polynomial 35, [44, 12, 101], ⟨24, true, (372031/1000000)⟩⟩, ⟨.polynomial 84, [109, 12, 93], ⟨39, true, (187823/500000)⟩⟩, ⟨.polynomial 37, [16, 109, 92], ⟨45, true, (30223/100000)⟩⟩, ⟨.polynomial 38, [17, 5, 89], ⟨49, true, (333199/1000000)⟩⟩, ⟨.polynomial 39, [108, 103, 25], ⟨235, true, (65667/200000)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (65667/200000)⟩, ⟨49, true, (333199/1000000)⟩, ⟨45, true, (30223/100000)⟩, ⟨39, true, (187823/500000)⟩, ⟨24, true, (372031/1000000)⟩, ⟨379, true, (13379/100000)⟩, ⟨148, true, (232757/1000000)⟩, ⟨79, true, (123969/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 85, [109, 20, 97], ⟨239, true, (338177/1000000)⟩⟩, ⟨.polynomial 86, [105, 15, 10], ⟨258, true, (79839/200000)⟩⟩, ⟨.polynomial 87, [17, 16, 12], ⟨128, true, (4211/12500)⟩⟩, ⟨.polynomial 94, [16, 101, 57], ⟨134, true, (43831/100000)⟩⟩, ⟨.polynomial 89, [105, 9, 95], ⟨349, true, (90067/200000)⟩⟩, ⟨.polynomial 43, [29, 10, 92], ⟨359, true, (364581/1000000)⟩⟩, ⟨.polynomial 44, [104, 61, 16], ⟨138, true, (327487/1000000)⟩⟩, ⟨.polynomial 46, [25, 98, 93], ⟨489, true, (175561/500000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (175561/500000)⟩, ⟨138, true, (327487/1000000)⟩, ⟨359, true, (364581/1000000)⟩, ⟨349, true, (90067/200000)⟩, ⟨134, true, (43831/100000)⟩, ⟨128, true, (4211/12500)⟩, ⟨258, true, (79839/200000)⟩, ⟨239, true, (338177/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [29], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 49, [5], ⟨145, false, (56169/100000)⟩⟩, ⟨.polynomial 50, [33], ⟨135, false, (874789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [96, 117, 28, 60, 51, 119, 111], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [96, 115, 124, 58, 126, 12], ⟨357, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [95, 27, 123, 62, 15, 51, 107], ⟨456, true, (2697/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 28, 124, 63, 36, 121, 20], ⟨146, true, (50201/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 29, 125, 64, 34, 52, 33], ⟨467, true, (82003/500000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (82003/500000)⟩, ⟨146, true, (50201/250000)⟩, ⟨456, true, (2697/15625)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874789/1000000)⟩, ⟨145, false, (56169/100000)⟩, ⟨13, true, (10811/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨467, true, (82003/500000)⟩, ⟨146, true, (50201/250000)⟩, ⟨456, true, (2697/15625)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874789/1000000)⟩, ⟨145, false, (56169/100000)⟩, ⟨13, true, (10811/100000)⟩, ⟨489, true, (175561/500000)⟩, ⟨138, true, (327487/1000000)⟩, ⟨359, true, (364581/1000000)⟩, ⟨349, true, (90067/200000)⟩, ⟨128, true, (4211/12500)⟩, ⟨258, true, (79839/200000)⟩, ⟨239, true, (338177/1000000)⟩, ⟨49, true, (333199/1000000)⟩, ⟨39, true, (187823/500000)⟩, ⟨24, true, (372031/1000000)⟩, ⟨379, true, (13379/100000)⟩, ⟨148, true, (232757/1000000)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (227179/1000000)⟩, ⟨568, true, (51373/250000)⟩, ⟨168, true, (113039/1000000)⟩, ⟨178, true, (24469/125000)⟩, ⟨578, true, (14067/125000)⟩, ⟨346, true, (1853/12500)⟩, ⟨268, true, (100703/1000000)⟩, ⟨69, true, (94823/500000)⟩, ⟨478, true, (82561/500000)⟩, ⟨47, true, (11623/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (65179/500000)⟩, ⟨345, true, (125211/1000000)⟩, ⟨248, true, (73313/500000)⟩, ⟨356, true, (28467/200000)⟩, ⟨156, true, (5284/15625)⟩, ⟨139, true, (370047/1000000)⟩, ⟨56, true, (81889/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (380009/1000000)⟩, ⟨137, true, (46767/125000)⟩, ⟨37, true, (18249/50000)⟩, ⟨279, true, (9459/62500)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (25309/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 37, 38, 39, 41, 42, 47, 49, 55, 56, 57, 58, 59, 60, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 27, 90, 45, 15, 85, 8], ⟨469, true, (39581/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 28, 91, 46, 21, 44, 68], ⟨679, true, (53967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 37, 40, 95, 93, 39, 72], ⟨169, true, (39307/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 6, 95, 45, 94, 40, 73], ⟨179, true, (24479/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 8, 94, 97, 48, 45, 28], ⟨167, true, (161473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 7, 89, 91, 100, 37, 36], ⟨16, true, (100071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 7, 84, 32, 102, 23, 101], ⟨26, true, (128991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 79, 25, 88, 14, 39, 98], ⟨17, true, (100679/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (100679/1000000)⟩, ⟨26, true, (128991/1000000)⟩, ⟨16, true, (100071/1000000)⟩, ⟨167, true, (161473/1000000)⟩, ⟨179, true, (24479/200000)⟩, ⟨169, true, (39307/200000)⟩, ⟨679, true, (53967/500000)⟩, ⟨469, true, (39581/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 44, 86, 43, 55, 14], ⟨456, false, (100783/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 80, 50, 12, 105, 49, 104], ⟨27, true, (863/4000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 81, 51, 13, 57, 58], ⟨347, false, (23343/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 8, 88, 89, 90, 21], ⟨356, true, (71339/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 9, 89, 90, 92, 31, 20], ⟨468, true, (146627/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 9, 85, 86, 0, 36, 34], ⟨678, true, (138623/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [65, 81, 86, 43, 40, 18, 91], ⟨367, true, (1627/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 39, 40, 86, 53, 9, 105], ⟨67, true, (37163/250000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (37163/250000)⟩, ⟨367, true, (1627/15625)⟩, ⟨678, true, (138623/1000000)⟩, ⟨468, true, (146627/1000000)⟩, ⟨356, true, (71339/500000)⟩, ⟨347, false, (23343/50000)⟩, ⟨27, true, (863/4000)⟩, ⟨456, false, (100783/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 83, 84, 41, 110, 55, 32], ⟨37, true, (370427/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 84, 85, 42, 96, 26, 54], ⟨137, true, (38361/100000)⟩⟩, ⟨.polynomial 53, [8, 110, 101], ⟨25, true, (1607/4000)⟩⟩, ⟨.polynomial 55, [112, 109, 23], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 56, [112, 4, 89], ⟨56, true, (83663/250000)⟩⟩, ⟨.polynomial 95, [110, 103, 6], ⟨237, true, (18133/62500)⟩⟩, ⟨.polynomial 59, [108, 106, 24], ⟨245, true, (22413/62500)⟩⟩, ⟨.polynomial 60, [109, 105, 23], ⟨247, true, (175003/500000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (175003/500000)⟩, ⟨245, true, (22413/62500)⟩, ⟨237, true, (18133/62500)⟩, ⟨56, true, (83663/250000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨25, true, (1607/4000)⟩, ⟨137, true, (38361/100000)⟩, ⟨37, true, (370427/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [106, 51, 10], ⟨278, true, (166163/500000)⟩⟩, ⟨.polynomial 64, [28, 43, 93], ⟨359, true, (182291/500000)⟩⟩, ⟨.polynomial 65, [104, 30, 49], ⟨138, true, (163971/500000)⟩⟩, ⟨.polynomial 66, [105, 104, 24], ⟨139, true, (76507/200000)⟩⟩, ⟨.polynomial 67, [101, 100, 24], ⟨149, true, (61679/200000)⟩⟩, ⟨.polynomial 68, [100, 98, 24], ⟨156, true, (347473/1000000)⟩⟩, ⟨.polynomial 69, [99, 98, 28], ⟨569, true, (146967/500000)⟩⟩, ⟨.polynomial 4, [119, 116, 45, 65, 86], ⟨234, true, (130209/1000000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (130209/1000000)⟩, ⟨569, true, (146967/500000)⟩, ⟨156, true, (347473/1000000)⟩, ⟨149, true, (61679/200000)⟩, ⟨139, true, (76507/200000)⟩, ⟨138, true, (163971/500000)⟩, ⟨359, true, (182291/500000)⟩, ⟨278, true, (166163/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨234, true, (130209/1000000)⟩, ⟨569, true, (146967/500000)⟩, ⟨156, true, (347473/1000000)⟩, ⟨149, true, (61679/200000)⟩, ⟨139, true, (76507/200000)⟩, ⟨138, true, (163971/500000)⟩, ⟨359, true, (182291/500000)⟩, ⟨278, true, (166163/500000)⟩, ⟨247, true, (175003/500000)⟩, ⟨245, true, (22413/62500)⟩, ⟨237, true, (18133/62500)⟩, ⟨56, true, (83663/250000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨25, true, (1607/4000)⟩, ⟨137, true, (38361/100000)⟩, ⟨37, true, (370427/1000000)⟩, ⟨468, true, (146627/1000000)⟩, ⟨356, true, (71339/500000)⟩, ⟨347, false, (23343/50000)⟩, ⟨27, true, (863/4000)⟩, ⟨456, false, (100783/250000)⟩, ⟨17, true, (100679/1000000)⟩, ⟨26, true, (128991/1000000)⟩, ⟨16, true, (100071/1000000)⟩, ⟨179, true, (24479/200000)⟩, ⟨169, true, (39307/200000)⟩, ⟨469, true, (39581/100000)⟩, ⟨146, true, (50201/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874789/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨489, true, (175561/500000)⟩, ⟨349, true, (90067/200000)⟩, ⟨128, true, (4211/12500)⟩, ⟨258, true, (79839/200000)⟩, ⟨379, true, (13379/100000)⟩, ⟨148, true, (232757/1000000)⟩, ⟨568, true, (51373/250000)⟩, ⟨178, true, (24469/125000)⟩, ⟨69, true, (94823/500000)⟩, ⟨47, true, (11623/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (125211/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 36, 37, 39, 40, 43, 44, 45, 50, 51, 54, 56, 60, 62, 63, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [42, 5, 77, 76, 45], ⟨358, true, (36617/250000)⟩⟩, ⟨.polynomial 90, [78, 5, 33, 6, 46], ⟨389, true, (127087/500000)⟩⟩, ⟨.polynomial 71, [2, 74, 11, 79, 46], ⟨248, true, (74281/500000)⟩⟩, ⟨.polynomial 73, [79, 75, 2, 76, 50], ⟨345, true, (7849/62500)⟩⟩, ⟨.polynomial 13, [96, 7, 92, 88, 58], ⟨14, true, (130527/1000000)⟩⟩, ⟨.polynomial 96, [97, 43, 26, 38, 60], ⟨18, true, (115239/1000000)⟩⟩, ⟨.polynomial 97, [89, 8, 87, 33, 26], ⟨126, true, (31621/250000)⟩⟩, ⟨.polynomial 74, [90, 8, 88, 33, 27], ⟨269, true, (159119/1000000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (159119/1000000)⟩, ⟨126, true, (31621/250000)⟩, ⟨18, true, (115239/1000000)⟩, ⟨14, true, (130527/1000000)⟩, ⟨345, true, (7849/62500)⟩, ⟨248, true, (74281/500000)⟩, ⟨389, true, (127087/500000)⟩, ⟨358, true, (36617/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 98, [48, 88, 97, 16, 70], ⟨457, true, (93967/1000000)⟩⟩, ⟨.polynomial 91, [28, 79, 30, 17, 64], ⟨47, true, (122273/1000000)⟩⟩, ⟨.polynomial 99, [20, 79, 18, 45, 28], ⟨279, true, (158097/1000000)⟩⟩, ⟨.polynomial 100, [21, 79, 91, 25, 66], ⟨357, true, (138533/1000000)⟩⟩, ⟨.polynomial 15, [20, 76, 19, 81, 65], ⟨478, true, (168389/1000000)⟩⟩, ⟨.polynomial 20, [10, 52, 44, 35, 95, 100, 65], ⟨46, true, (78727/500000)⟩⟩, ⟨.polynomial 75, [81, 104, 18, 25, 20, 37, 43], ⟨69, true, (49483/250000)⟩⟩, ⟨.polynomial 77, [87, 101, 14, 98, 92, 96, 59], ⟨268, true, (25261/250000)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (25261/250000)⟩, ⟨69, true, (49483/250000)⟩, ⟨46, true, (78727/500000)⟩, ⟨478, true, (168389/1000000)⟩, ⟨357, true, (138533/1000000)⟩, ⟨279, true, (158097/1000000)⟩, ⟨47, true, (122273/1000000)⟩, ⟨457, true, (93967/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [13, 90, 47, 102, 98, 44, 68], ⟨346, true, (7477/50000)⟩⟩, ⟨.polynomial 92, [97, 48, 24, 88, 51, 86, 73], ⟨578, true, (114873/1000000)⟩⟩, ⟨.polynomial 93, [95, 42, 49, 32, 16, 88, 69], ⟨178, true, (101773/500000)⟩⟩, ⟨.polynomial 81, [95, 106, 60, 47, 49, 56, 79], ⟨168, true, (57009/500000)⟩⟩, ⟨.polynomial 82, [16, 0, 93, 48, 96, 36, 65], ⟨568, true, (208167/1000000)⟩⟩, ⟨.polynomial 83, [57, 95, 26, 47, 98, 46, 66], ⟨689, true, (58851/250000)⟩⟩, ⟨.polynomial 32, [113, 46, 63, 57, 52, 87, 51], ⟨79, true, (125127/1000000)⟩⟩, ⟨.polynomial 33, [107, 87, 56, 92, 20, 47, 76], ⟨148, true, (7379/31250)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (7379/31250)⟩, ⟨79, true, (125127/1000000)⟩, ⟨689, true, (58851/250000)⟩, ⟨568, true, (208167/1000000)⟩, ⟨168, true, (57009/500000)⟩, ⟨178, true, (101773/500000)⟩, ⟨578, true, (114873/1000000)⟩, ⟨346, true, (7477/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [100, 88, 29, 89, 23, 48, 71], ⟨379, true, (2103/15625)⟩⟩, ⟨.polynomial 35, [47, 11, 108], ⟨24, true, (75889/200000)⟩⟩, ⟨.polynomial 84, [116, 11, 100], ⟨39, true, (95983/250000)⟩⟩, ⟨.polynomial 37, [17, 116, 18], ⟨45, true, (7731/25000)⟩⟩, ⟨.polynomial 38, [18, 5, 97], ⟨49, true, (851/2500)⟩⟩, ⟨.polynomial 85, [115, 21, 103], ⟨239, true, (345119/1000000)⟩⟩, ⟨.polynomial 86, [111, 14, 9], ⟨258, true, (402211/1000000)⟩⟩, ⟨.polynomial 87, [24, 15, 11], ⟨128, true, (170773/500000)⟩⟩]
def state35 : List Endpoint := [⟨128, true, (170773/500000)⟩, ⟨258, true, (402211/1000000)⟩, ⟨239, true, (345119/1000000)⟩, ⟨49, true, (851/2500)⟩, ⟨45, true, (7731/25000)⟩, ⟨39, true, (95983/250000)⟩, ⟨24, true, (75889/200000)⟩, ⟨379, true, (2103/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨128, true, (170773/500000)⟩, ⟨258, true, (402211/1000000)⟩, ⟨239, true, (345119/1000000)⟩, ⟨49, true, (851/2500)⟩, ⟨45, true, (7731/25000)⟩, ⟨39, true, (95983/250000)⟩, ⟨24, true, (75889/200000)⟩, ⟨379, true, (2103/15625)⟩, ⟨148, true, (7379/31250)⟩, ⟨79, true, (125127/1000000)⟩, ⟨689, true, (58851/250000)⟩, ⟨568, true, (208167/1000000)⟩, ⟨168, true, (57009/500000)⟩, ⟨178, true, (101773/500000)⟩, ⟨578, true, (114873/1000000)⟩, ⟨346, true, (7477/50000)⟩, ⟨268, true, (25261/250000)⟩, ⟨69, true, (49483/250000)⟩, ⟨46, true, (78727/500000)⟩, ⟨478, true, (168389/1000000)⟩, ⟨357, true, (138533/1000000)⟩, ⟨279, true, (158097/1000000)⟩, ⟨47, true, (122273/1000000)⟩, ⟨457, true, (93967/1000000)⟩, ⟨18, true, (115239/1000000)⟩, ⟨14, true, (130527/1000000)⟩, ⟨345, true, (7849/62500)⟩, ⟨248, true, (74281/500000)⟩, ⟨234, true, (130209/1000000)⟩, ⟨156, true, (347473/1000000)⟩, ⟨139, true, (76507/200000)⟩, ⟨247, true, (175003/500000)⟩, ⟨245, true, (22413/62500)⟩, ⟨56, true, (83663/250000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨25, true, (1607/4000)⟩, ⟨137, true, (38361/100000)⟩, ⟨37, true, (370427/1000000)⟩, ⟨356, true, (71339/500000)⟩, ⟨17, true, (100679/1000000)⟩, ⟨26, true, (128991/1000000)⟩, ⟨146, true, (50201/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 34, 36, 40, 41, 43, 44, 45, 46, 47, 49, 53, 54, 59, 60, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 94, [15, 74, 41], ⟨134, true, (27709/62500)⟩⟩, ⟨.polynomial 89, [78, 8, 70], ⟨349, true, (451137/1000000)⟩⟩, ⟨.polynomial 43, [22, 9, 67], ⟨359, true, (2929/8000)⟩⟩, ⟨.polynomial 44, [77, 45, 15], ⟨138, true, (328921/1000000)⟩⟩, ⟨.polynomial 101, [27, 74, 72], ⟨145, true, (279967/1000000)⟩⟩, ⟨.polynomial 46, [24, 74, 69], ⟨489, true, (354389/1000000)⟩⟩, ⟨.polynomial 102, [34], ⟨123, true, (130209/1000000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (720033/1000000)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (720033/1000000)⟩, ⟨123, true, (130209/1000000)⟩, ⟨489, true, (354389/1000000)⟩, ⟨145, true, (279967/1000000)⟩, ⟨138, true, (328921/1000000)⟩, ⟨359, true, (2929/8000)⟩, ⟨349, true, (451137/1000000)⟩, ⟨134, true, (27709/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [7], ⟨145, false, (34791/62500)⟩⟩, ⟨.polynomial 50, [35], ⟨135, false, (54651/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 92, 28, 50, 44, 94, 86], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 27, 97, 51, 15, 43, 83], ⟨456, true, (87181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 28, 98, 52, 37, 95, 20], ⟨146, true, (40421/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 29, 99, 53, 35, 44, 32], ⟨467, true, (169687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [75, 30, 100, 54, 17, 95, 8], ⟨469, true, (40103/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 31, 101, 55, 24, 36, 79], ⟨679, true, (21851/200000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (21851/200000)⟩, ⟨469, true, (40103/100000)⟩, ⟨467, true, (169687/1000000)⟩, ⟨146, true, (40421/200000)⟩, ⟨456, true, (87181/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (54651/62500)⟩, ⟨145, false, (34791/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 54, 49, 105, 103, 46, 83], ⟨169, true, (101773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 37, 105, 54, 104, 47, 84], ⟨179, true, (3093/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [77, 7, 104, 107, 57, 54, 31], ⟨167, true, (164461/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 7, 99, 101, 110, 44, 62], ⟨16, true, (50047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 7, 94, 35, 112, 26, 111], ⟨26, true, (129997/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 50, 95, 59, 66, 12], ⟨456, false, (397847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 90, 58, 42, 114, 57, 113], ⟨27, true, (228449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 91, 59, 43, 68, 15], ⟨347, false, (92363/200000)⟩⟩]
def state38 : List Endpoint := [⟨347, false, (92363/200000)⟩, ⟨27, true, (228449/1000000)⟩, ⟨456, false, (397847/1000000)⟩, ⟨26, true, (129997/1000000)⟩, ⟨16, true, (50047/500000)⟩, ⟨167, true, (164461/1000000)⟩, ⟨179, true, (3093/25000)⟩, ⟨169, true, (101773/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [74, 7, 97, 98, 99, 21], ⟨356, true, (71443/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [75, 8, 98, 99, 101, 33, 19], ⟨468, true, (147521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 8, 95, 96, 0, 38, 36], ⟨678, true, (4401/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [75, 91, 96, 46, 52, 51, 114], ⟨17, true, (12613/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [76, 92, 97, 47, 43, 17, 101], ⟨367, true, (26077/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [76, 42, 43, 97, 62, 9, 115], ⟨67, true, (152573/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [76, 94, 95, 44, 120, 64, 35], ⟨37, true, (7447/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 95, 96, 45, 106, 27, 61], ⟨137, true, (96707/250000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (96707/250000)⟩, ⟨37, true, (7447/20000)⟩, ⟨67, true, (152573/1000000)⟩, ⟨367, true, (26077/250000)⟩, ⟨17, true, (12613/125000)⟩, ⟨678, true, (4401/31250)⟩, ⟨468, true, (147521/1000000)⟩, ⟨356, true, (71443/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨137, true, (96707/250000)⟩, ⟨37, true, (7447/20000)⟩, ⟨67, true, (152573/1000000)⟩, ⟨367, true, (26077/250000)⟩, ⟨17, true, (12613/125000)⟩, ⟨678, true, (4401/31250)⟩, ⟨468, true, (147521/1000000)⟩, ⟨356, true, (71443/500000)⟩, ⟨347, false, (92363/200000)⟩, ⟨27, true, (228449/1000000)⟩, ⟨456, false, (397847/1000000)⟩, ⟨26, true, (129997/1000000)⟩, ⟨16, true, (50047/500000)⟩, ⟨167, true, (164461/1000000)⟩, ⟨179, true, (3093/25000)⟩, ⟨169, true, (101773/500000)⟩, ⟨679, true, (21851/200000)⟩, ⟨469, true, (40103/100000)⟩, ⟨467, true, (169687/1000000)⟩, ⟨146, true, (40421/200000)⟩, ⟨456, true, (87181/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (54651/62500)⟩, ⟨134, false, (720033/1000000)⟩, ⟨123, true, (130209/1000000)⟩, ⟨489, true, (354389/1000000)⟩, ⟨145, true, (279967/1000000)⟩, ⟨359, true, (2929/8000)⟩, ⟨349, true, (451137/1000000)⟩, ⟨128, true, (170773/500000)⟩, ⟨258, true, (402211/1000000)⟩, ⟨239, true, (345119/1000000)⟩, ⟨379, true, (2103/15625)⟩, ⟨148, true, (7379/31250)⟩, ⟨568, true, (208167/1000000)⟩, ⟨168, true, (57009/500000)⟩, ⟨178, true, (101773/500000)⟩, ⟨268, true, (25261/250000)⟩, ⟨69, true, (49483/250000)⟩, ⟨47, true, (122273/1000000)⟩, ⟨345, true, (7849/62500)⟩, ⟨248, true, (74281/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 39, 40, 43, 44, 45, 48, 49, 54, 58, 59, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [9, 86, 77], ⟨25, true, (414449/1000000)⟩⟩, ⟨.polynomial 55, [88, 85, 22], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 56, [88, 4, 66], ⟨56, true, (338573/1000000)⟩⟩, ⟨.polynomial 95, [86, 79, 6], ⟨237, true, (72577/250000)⟩⟩, ⟨.polynomial 59, [84, 82, 24], ⟨245, true, (180181/500000)⟩⟩, ⟨.polynomial 60, [85, 81, 23], ⟨247, true, (355687/1000000)⟩⟩, ⟨.polynomial 62, [82, 43, 11], ⟨278, true, (83719/250000)⟩⟩, ⟨.polynomial 65, [79, 28, 42], ⟨138, true, (328983/1000000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (328983/1000000)⟩, ⟨278, true, (83719/250000)⟩, ⟨247, true, (355687/1000000)⟩, ⟨245, true, (180181/500000)⟩, ⟨237, true, (72577/250000)⟩, ⟨56, true, (338573/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨25, true, (414449/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [80, 79, 23], ⟨139, true, (194773/500000)⟩⟩, ⟨.polynomial 67, [77, 76, 23], ⟨149, true, (7743/25000)⟩⟩, ⟨.polynomial 68, [76, 74, 23], ⟨156, true, (350461/1000000)⟩⟩, ⟨.polynomial 69, [75, 74, 27], ⟨569, true, (59051/200000)⟩⟩, ⟨.polynomial 4, [94, 91, 43, 53, 62], ⟨234, true, (33033/250000)⟩⟩, ⟨.polynomial 70, [53, 5, 87, 86, 36], ⟨358, true, (18377/125000)⟩⟩, ⟨.polynomial 90, [88, 5, 42, 6, 37], ⟨389, true, (128219/500000)⟩⟩, ⟨.polynomial 71, [2, 85, 10, 89, 58], ⟨248, true, (149679/1000000)⟩⟩]
def state41 : List Endpoint := [⟨248, true, (149679/1000000)⟩, ⟨389, true, (128219/500000)⟩, ⟨358, true, (18377/125000)⟩, ⟨234, true, (33033/250000)⟩, ⟨569, true, (59051/200000)⟩, ⟨156, true, (350461/1000000)⟩, ⟨149, true, (7743/25000)⟩, ⟨139, true, (194773/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 103, [11, 33, 96, 85, 70], ⟨456, true, (174747/1000000)⟩⟩, ⟨.polynomial 73, [90, 87, 3, 43, 62], ⟨345, true, (25187/200000)⟩⟩, ⟨.polynomial 104, [107, 18, 22, 42, 71], ⟨13, true, (27147/250000)⟩⟩, ⟨.polynomial 13, [108, 9, 104, 100, 71], ⟨14, true, (130763/1000000)⟩⟩, ⟨.polynomial 96, [109, 56, 24, 49, 73], ⟨18, true, (2361/20000)⟩⟩, ⟨.polynomial 14, [2, 86, 106, 94, 69], ⟨15, true, (54087/500000)⟩⟩, ⟨.polynomial 97, [102, 11, 100, 41, 32], ⟨126, true, (64583/500000)⟩⟩, ⟨.polynomial 74, [103, 11, 101, 40, 33], ⟨269, true, (81381/500000)⟩⟩]
def state42 : List Endpoint := [⟨269, true, (81381/500000)⟩, ⟨126, true, (64583/500000)⟩, ⟨15, true, (54087/500000)⟩, ⟨18, true, (2361/20000)⟩, ⟨14, true, (130763/1000000)⟩, ⟨13, true, (27147/250000)⟩, ⟨345, true, (25187/200000)⟩, ⟨456, true, (174747/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 98, [63, 101, 110, 18, 84], ⟨457, true, (9633/100000)⟩⟩, ⟨.polynomial 91, [34, 93, 29, 19, 78], ⟨47, true, (5053/40000)⟩⟩, ⟨.polynomial 99, [22, 93, 20, 58, 34], ⟨279, true, (162123/1000000)⟩⟩, ⟨.polynomial 100, [23, 93, 104, 27, 80], ⟨357, true, (4351/31250)⟩⟩, ⟨.polynomial 15, [22, 90, 21, 95, 79], ⟨478, true, (8521/50000)⟩⟩, ⟨.polynomial 20, [13, 67, 54, 40, 108, 113, 79], ⟨46, true, (79999/500000)⟩⟩, ⟨.polynomial 75, [95, 117, 21, 27, 57, 42, 52], ⟨69, true, (202633/1000000)⟩⟩, ⟨.polynomial 77, [101, 114, 17, 111, 105, 109, 74], ⟨268, true, (10121/100000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (10121/100000)⟩, ⟨69, true, (202633/1000000)⟩, ⟨46, true, (79999/500000)⟩, ⟨478, true, (8521/50000)⟩, ⟨357, true, (4351/31250)⟩, ⟨279, true, (162123/1000000)⟩, ⟨47, true, (5053/40000)⟩, ⟨457, true, (9633/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 22, [16, 103, 57, 115, 111, 53, 82], ⟨346, true, (75027/500000)⟩⟩, ⟨.polynomial 92, [110, 58, 26, 102, 63, 100, 87], ⟨578, true, (11581/100000)⟩⟩, ⟨.polynomial 93, [108, 48, 59, 34, 19, 102, 83], ⟨178, true, (206817/1000000)⟩⟩, ⟨.polynomial 81, [108, 119, 13, 56, 16, 69, 93], ⟨168, true, (57239/500000)⟩⟩, ⟨.polynomial 82, [18, 0, 62, 57, 109, 42, 59], ⟨568, true, (6551/31250)⟩⟩, ⟨.polynomial 83, [70, 108, 29, 54, 111, 52, 60], ⟨689, true, (240019/1000000)⟩⟩, ⟨.polynomial 32, [126, 52, 16, 70, 19, 101, 60], ⟨79, true, (15799/125000)⟩⟩, ⟨.polynomial 33, [120, 101, 68, 106, 23, 53, 90], ⟨148, true, (29771/125000)⟩⟩]
def state44 : List Endpoint := [⟨148, true, (29771/125000)⟩, ⟨79, true, (15799/125000)⟩, ⟨689, true, (240019/1000000)⟩, ⟨568, true, (6551/31250)⟩, ⟨168, true, (57239/500000)⟩, ⟨178, true, (206817/1000000)⟩, ⟨578, true, (11581/100000)⟩, ⟨346, true, (75027/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨148, true, (29771/125000)⟩, ⟨79, true, (15799/125000)⟩, ⟨689, true, (240019/1000000)⟩, ⟨568, true, (6551/31250)⟩, ⟨168, true, (57239/500000)⟩, ⟨178, true, (206817/1000000)⟩, ⟨578, true, (11581/100000)⟩, ⟨346, true, (75027/500000)⟩, ⟨268, true, (10121/100000)⟩, ⟨69, true, (202633/1000000)⟩, ⟨46, true, (79999/500000)⟩, ⟨478, true, (8521/50000)⟩, ⟨357, true, (4351/31250)⟩, ⟨279, true, (162123/1000000)⟩, ⟨47, true, (5053/40000)⟩, ⟨457, true, (9633/100000)⟩, ⟨269, true, (81381/500000)⟩, ⟨126, true, (64583/500000)⟩, ⟨15, true, (54087/500000)⟩, ⟨18, true, (2361/20000)⟩, ⟨14, true, (130763/1000000)⟩, ⟨345, true, (25187/200000)⟩, ⟨456, true, (174747/1000000)⟩, ⟨248, true, (149679/1000000)⟩, ⟨358, true, (18377/125000)⟩, ⟨234, true, (33033/250000)⟩, ⟨156, true, (350461/1000000)⟩, ⟨139, true, (194773/500000)⟩, ⟨138, true, (328983/1000000)⟩, ⟨247, true, (355687/1000000)⟩, ⟨56, true, (338573/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨25, true, (414449/1000000)⟩, ⟨137, true, (96707/250000)⟩, ⟨37, true, (7447/20000)⟩, ⟨17, true, (12613/125000)⟩, ⟨356, true, (71443/500000)⟩, ⟨26, true, (129997/1000000)⟩, ⟨179, true, (3093/25000)⟩, ⟨146, true, (40421/200000)⟩, ⟨368, true, (24393/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31, 32, 34, 37, 38, 39, 40, 41, 44, 47, 51, 54, 59, 61, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [72, 61, 28, 62, 24, 38, 44], ⟨379, true, (135019/1000000)⟩⟩, ⟨.polynomial 35, [38, 11, 80], ⟨24, true, (76599/200000)⟩⟩, ⟨.polynomial 84, [88, 11, 72], ⟨39, true, (388633/1000000)⟩⟩, ⟨.polynomial 37, [17, 88, 18], ⟨45, true, (63131/200000)⟩⟩, ⟨.polynomial 38, [18, 5, 70], ⟨49, true, (345717/1000000)⟩⟩, ⟨.polynomial 85, [87, 21, 75], ⟨239, true, (174381/500000)⟩⟩, ⟨.polynomial 40, [85, 83, 28], ⟨245, true, (360747/1000000)⟩⟩, ⟨.polynomial 86, [84, 15, 10], ⟨258, true, (201921/500000)⟩⟩]
def state45 : List Endpoint := [⟨258, true, (201921/500000)⟩, ⟨245, true, (360747/1000000)⟩, ⟨239, true, (174381/500000)⟩, ⟨49, true, (345717/1000000)⟩, ⟨45, true, (63131/200000)⟩, ⟨39, true, (388633/1000000)⟩, ⟨24, true, (76599/200000)⟩, ⟨379, true, (135019/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 87, [25, 16, 12], ⟨128, true, (172427/500000)⟩⟩, ⟨.polynomial 94, [16, 80, 48], ⟨134, true, (445159/1000000)⟩⟩, ⟨.polynomial 89, [84, 9, 76], ⟨349, true, (112891/250000)⟩⟩, ⟨.polynomial 43, [23, 10, 73], ⟨359, true, (367251/1000000)⟩⟩, ⟨.polynomial 44, [83, 52, 16], ⟨138, true, (329443/1000000)⟩⟩, ⟨.polynomial 101, [28, 80, 78], ⟨145, true, (28233/100000)⟩⟩, ⟨.polynomial 46, [25, 80, 75], ⟨489, true, (17821/50000)⟩⟩, ⟨.polynomial 102, [40], ⟨123, true, (33033/250000)⟩⟩]
def state46 : List Endpoint := [⟨123, true, (33033/250000)⟩, ⟨489, true, (17821/50000)⟩, ⟨145, true, (28233/100000)⟩, ⟨138, true, (329443/1000000)⟩, ⟨359, true, (367251/1000000)⟩, ⟨349, true, (112891/250000)⟩, ⟨134, true, (445159/1000000)⟩, ⟨128, true, (172427/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [2], ⟨134, false, (71767/100000)⟩⟩, ⟨.polynomial 49, [7], ⟨145, false, (554841/1000000)⟩⟩, ⟨.polynomial 50, [39], ⟨135, false, (174813/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 98, 29, 56, 50, 100, 92], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 28, 103, 57, 16, 13, 89], ⟨456, true, (43977/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 29, 104, 58, 41, 101, 21], ⟨146, true, (202899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 30, 105, 59, 36, 51, 33], ⟨467, true, (1389/8000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 31, 106, 60, 18, 101, 8], ⟨469, true, (10119/25000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (10119/25000)⟩, ⟨467, true, (1389/8000)⟩, ⟨146, true, (202899/1000000)⟩, ⟨456, true, (43977/250000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (174813/200000)⟩, ⟨145, false, (554841/1000000)⟩, ⟨134, false, (71767/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 32, 107, 61, 25, 37, 85], ⟨679, true, (55071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 61, 55, 111, 109, 52, 89], ⟨169, true, (4151/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 38, 111, 60, 110, 53, 90], ⟨179, true, (7779/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 7, 110, 113, 62, 60, 32], ⟨167, true, (33137/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 7, 105, 107, 116, 48, 46], ⟨16, true, (50067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [82, 5, 45, 108, 22, 97], ⟨456, true, (88229/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 8, 101, 37, 119, 28, 118], ⟨26, true, (130579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 57, 102, 67, 73, 13], ⟨456, false, (396033/1000000)⟩⟩]
def state48 : List Endpoint := [⟨456, false, (396033/1000000)⟩, ⟨26, true, (130579/1000000)⟩, ⟨456, true, (88229/500000)⟩, ⟨16, true, (50067/500000)⟩, ⟨167, true, (33137/200000)⟩, ⟨179, true, (7779/62500)⟩, ⟨169, true, (4151/20000)⟩, ⟨679, true, (55071/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 97, 65, 44, 121, 64, 120], ⟨27, true, (235261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 98, 66, 45, 75, 16], ⟨347, false, (459121/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [81, 8, 104, 105, 106, 22], ⟨356, true, (71519/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [82, 9, 105, 106, 108, 35, 20], ⟨468, true, (14807/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [82, 9, 102, 103, 0, 40, 38], ⟨678, true, (71013/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [82, 98, 103, 48, 57, 56, 121], ⟨17, true, (101307/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [83, 99, 104, 49, 45, 18, 108], ⟨367, true, (104377/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [83, 44, 45, 104, 69, 10, 122], ⟨67, true, (30899/200000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (30899/200000)⟩, ⟨367, true, (104377/1000000)⟩, ⟨17, true, (101307/1000000)⟩, ⟨678, true, (71013/500000)⟩, ⟨468, true, (14807/100000)⟩, ⟨356, true, (71519/500000)⟩, ⟨347, false, (459121/1000000)⟩, ⟨27, true, (235261/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨67, true, (30899/200000)⟩, ⟨367, true, (104377/1000000)⟩, ⟨17, true, (101307/1000000)⟩, ⟨678, true, (71013/500000)⟩, ⟨468, true, (14807/100000)⟩, ⟨356, true, (71519/500000)⟩, ⟨347, false, (459121/1000000)⟩, ⟨27, true, (235261/1000000)⟩, ⟨456, false, (396033/1000000)⟩, ⟨26, true, (130579/1000000)⟩, ⟨456, true, (88229/500000)⟩, ⟨16, true, (50067/500000)⟩, ⟨167, true, (33137/200000)⟩, ⟨179, true, (7779/62500)⟩, ⟨169, true, (4151/20000)⟩, ⟨679, true, (55071/500000)⟩, ⟨469, true, (10119/25000)⟩, ⟨467, true, (1389/8000)⟩, ⟨146, true, (202899/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (174813/200000)⟩, ⟨134, false, (71767/100000)⟩, ⟨123, true, (33033/250000)⟩, ⟨489, true, (17821/50000)⟩, ⟨145, true, (28233/100000)⟩, ⟨138, true, (329443/1000000)⟩, ⟨359, true, (367251/1000000)⟩, ⟨349, true, (112891/250000)⟩, ⟨128, true, (172427/500000)⟩, ⟨258, true, (201921/500000)⟩, ⟨239, true, (174381/500000)⟩, ⟨45, true, (63131/200000)⟩, ⟨39, true, (388633/1000000)⟩, ⟨379, true, (135019/1000000)⟩, ⟨148, true, (29771/125000)⟩, ⟨568, true, (6551/31250)⟩, ⟨168, true, (57239/500000)⟩, ⟨178, true, (206817/1000000)⟩, ⟨578, true, (11581/100000)⟩, ⟨268, true, (10121/100000)⟩, ⟨69, true, (202633/1000000)⟩, ⟨47, true, (5053/40000)⟩, ⟨126, true, (64583/500000)⟩, ⟨345, true, (25187/200000)⟩, ⟨248, true, (149679/1000000)⟩, ⟨139, true, (194773/500000)⟩, ⟨38, true, (61593/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 37, 39, 40, 43, 44, 45, 46, 48, 49, 54, 57, 61, 63, 67, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [49, 66, 67, 38, 91, 46, 32], ⟨37, true, (186641/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 67, 68, 39, 78, 26, 46], ⟨137, true, (194219/500000)⟩⟩, ⟨.polynomial 53, [9, 91, 83], ⟨25, true, (421261/1000000)⟩⟩, ⟨.polynomial 55, [93, 90, 22], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 56, [93, 4, 72], ⟨56, true, (68099/200000)⟩⟩, ⟨.polynomial 95, [91, 85, 6], ⟨237, true, (290377/1000000)⟩⟩, ⟨.polynomial 59, [90, 88, 16], ⟨245, true, (181229/500000)⟩⟩, ⟨.polynomial 105, [91, 49, 25], ⟨124, true, (85013/200000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (85013/200000)⟩, ⟨245, true, (181229/500000)⟩, ⟨237, true, (290377/1000000)⟩, ⟨56, true, (68099/200000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨25, true, (421261/1000000)⟩, ⟨137, true, (194219/500000)⟩, ⟨37, true, (186641/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [92, 88, 25], ⟨247, true, (2877/8000)⟩⟩, ⟨.polynomial 62, [89, 48, 12], ⟨278, true, (84059/250000)⟩⟩, ⟨.polynomial 65, [86, 29, 46], ⟨138, true, (329451/1000000)⟩⟩, ⟨.polynomial 66, [87, 86, 25], ⟨139, true, (7871/20000)⟩⟩, ⟨.polynomial 67, [84, 83, 25], ⟨149, true, (4851/15625)⟩⟩, ⟨.polynomial 68, [83, 81, 25], ⟨156, true, (70337/200000)⟩⟩, ⟨.polynomial 69, [82, 81, 29], ⟨569, true, (148071/500000)⟩⟩, ⟨.polynomial 4, [100, 98, 45, 59, 70], ⟨234, true, (66597/500000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (66597/500000)⟩, ⟨569, true, (148071/500000)⟩, ⟨156, true, (70337/200000)⟩, ⟨149, true, (4851/15625)⟩, ⟨139, true, (7871/20000)⟩, ⟨138, true, (329451/1000000)⟩, ⟨278, true, (84059/250000)⟩, ⟨247, true, (2877/8000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 70, [59, 5, 94, 93, 37], ⟨358, true, (147743/1000000)⟩⟩, ⟨.polynomial 90, [95, 5, 44, 6, 38], ⟨389, true, (258291/1000000)⟩⟩, ⟨.polynomial 71, [2, 92, 11, 96, 66], ⟨248, true, (150639/1000000)⟩⟩, ⟨.polynomial 103, [12, 35, 103, 92, 78], ⟨456, true, (5539/31250)⟩⟩, ⟨.polynomial 106, [111, 94, 51, 3, 80], ⟨345, true, (126843/1000000)⟩⟩, ⟨.polynomial 104, [113, 19, 23, 43, 79], ⟨13, true, (54733/500000)⟩⟩, ⟨.polynomial 13, [114, 9, 110, 14, 79], ⟨14, true, (13101/100000)⟩⟩, ⟨.polynomial 96, [115, 60, 25, 51, 81], ⟨18, true, (14971/125000)⟩⟩]
def state52 : List Endpoint := [⟨18, true, (14971/125000)⟩, ⟨14, true, (13101/100000)⟩, ⟨13, true, (54733/500000)⟩, ⟨345, true, (126843/1000000)⟩, ⟨456, true, (5539/31250)⟩, ⟨248, true, (150639/1000000)⟩, ⟨389, true, (258291/1000000)⟩, ⟨358, true, (147743/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 14, [2, 93, 112, 101, 77], ⟨15, true, (108293/1000000)⟩⟩, ⟨.polynomial 97, [109, 11, 107, 43, 33], ⟨126, true, (16279/125000)⟩⟩, ⟨.polynomial 74, [110, 11, 108, 42, 34], ⟨269, true, (10287/62500)⟩⟩, ⟨.polynomial 98, [68, 108, 116, 18, 91], ⟨457, true, (97941/1000000)⟩⟩, ⟨.polynomial 91, [35, 100, 30, 19, 86], ⟨47, true, (5157/40000)⟩⟩, ⟨.polynomial 99, [23, 100, 20, 62, 35], ⟨279, true, (82289/500000)⟩⟩, ⟨.polynomial 100, [24, 100, 111, 28, 88], ⟨357, true, (139577/1000000)⟩⟩, ⟨.polynomial 15, [22, 97, 21, 102, 87], ⟨478, true, (10733/62500)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (10733/62500)⟩, ⟨357, true, (139577/1000000)⟩, ⟨279, true, (82289/500000)⟩, ⟨47, true, (5157/40000)⟩, ⟨457, true, (97941/1000000)⟩, ⟨269, true, (10287/62500)⟩, ⟨126, true, (16279/125000)⟩, ⟨15, true, (108293/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 20, [13, 72, 55, 41, 115, 119, 87], ⟨46, true, (161561/1000000)⟩⟩, ⟨.polynomial 75, [102, 123, 21, 28, 59, 44, 53], ⟨69, true, (51319/250000)⟩⟩, ⟨.polynomial 77, [108, 120, 17, 118, 112, 116, 82], ⟨268, true, (101431/1000000)⟩⟩, ⟨.polynomial 22, [16, 110, 58, 121, 118, 54, 90], ⟨346, true, (75189/500000)⟩⟩, ⟨.polynomial 92, [117, 59, 26, 109, 65, 107, 95], ⟨578, true, (116343/1000000)⟩⟩, ⟨.polynomial 93, [115, 50, 60, 35, 19, 109, 91], ⟨178, true, (208737/1000000)⟩⟩, ⟨.polynomial 81, [115, 125, 13, 57, 16, 73, 100], ⟨168, true, (114887/1000000)⟩⟩, ⟨.polynomial 82, [18, 0, 63, 58, 116, 43, 60], ⟨568, true, (8459/40000)⟩⟩]
def state54 : List Endpoint := [⟨568, true, (8459/40000)⟩, ⟨168, true, (114887/1000000)⟩, ⟨178, true, (208737/1000000)⟩, ⟨578, true, (116343/1000000)⟩, ⟨346, true, (75189/500000)⟩, ⟨268, true, (101431/1000000)⟩, ⟨69, true, (51319/250000)⟩, ⟨46, true, (161561/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨568, true, (8459/40000)⟩, ⟨168, true, (114887/1000000)⟩, ⟨178, true, (208737/1000000)⟩, ⟨578, true, (116343/1000000)⟩, ⟨346, true, (75189/500000)⟩, ⟨268, true, (101431/1000000)⟩, ⟨69, true, (51319/250000)⟩, ⟨46, true, (161561/1000000)⟩, ⟨478, true, (10733/62500)⟩, ⟨357, true, (139577/1000000)⟩, ⟨279, true, (82289/500000)⟩, ⟨47, true, (5157/40000)⟩, ⟨457, true, (97941/1000000)⟩, ⟨269, true, (10287/62500)⟩, ⟨126, true, (16279/125000)⟩, ⟨15, true, (108293/1000000)⟩, ⟨18, true, (14971/125000)⟩, ⟨14, true, (13101/100000)⟩, ⟨13, true, (54733/500000)⟩, ⟨345, true, (126843/1000000)⟩, ⟨456, true, (5539/31250)⟩, ⟨248, true, (150639/1000000)⟩, ⟨358, true, (147743/1000000)⟩, ⟨234, true, (66597/500000)⟩, ⟨156, true, (70337/200000)⟩, ⟨139, true, (7871/20000)⟩, ⟨138, true, (329451/1000000)⟩, ⟨247, true, (2877/8000)⟩, ⟨124, true, (85013/200000)⟩, ⟨56, true, (68099/200000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨25, true, (421261/1000000)⟩, ⟨137, true, (194219/500000)⟩, ⟨37, true, (186641/500000)⟩, ⟨17, true, (101307/1000000)⟩, ⟨356, true, (71519/500000)⟩, ⟨26, true, (130579/1000000)⟩, ⟨179, true, (7779/62500)⟩, ⟨169, true, (4151/20000)⟩, ⟨469, true, (10119/25000)⟩, ⟨146, true, (202899/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (174813/200000)⟩, ⟨134, false, (71767/100000)⟩, ⟨128, true, (172427/500000)⟩, ⟨379, true, (135019/1000000)⟩, ⟨148, true, (29771/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 31, 32, 35, 36, 37, 38, 39, 42, 45, 49, 53, 54, 56, 58, 59, 60, 61, 68, 73, 74, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [46, 75, 26, 39, 78, 38, 43], ⟨689, true, (121783/500000)⟩⟩, ⟨.polynomial 32, [92, 38, 16, 46, 19, 68, 43], ⟨79, true, (63599/500000)⟩⟩, ⟨.polynomial 33, [30, 68, 46, 73, 23, 39, 58], ⟨148, true, (239757/1000000)⟩⟩, ⟨.polynomial 34, [80, 69, 29, 70, 25, 40, 53], ⟨379, true, (135309/1000000)⟩⟩, ⟨.polynomial 35, [40, 11, 88], ⟨24, true, (19257/50000)⟩⟩, ⟨.polynomial 84, [95, 11, 80], ⟨39, true, (97819/250000)⟩⟩, ⟨.polynomial 37, [17, 95, 18], ⟨45, true, (159933/500000)⟩⟩, ⟨.polynomial 38, [18, 5, 78], ⟨49, true, (349123/1000000)⟩⟩]
def state55 : List Endpoint := [⟨49, true, (349123/1000000)⟩, ⟨45, true, (159933/500000)⟩, ⟨39, true, (97819/250000)⟩, ⟨24, true, (19257/50000)⟩, ⟨379, true, (135309/1000000)⟩, ⟨148, true, (239757/1000000)⟩, ⟨79, true, (63599/500000)⟩, ⟨689, true, (121783/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 85, [94, 21, 83], ⟨239, true, (5478/15625)⟩⟩, ⟨.polynomial 40, [93, 91, 29], ⟨245, true, (22703/62500)⟩⟩, ⟨.polynomial 107, [94, 24, 50], ⟨124, true, (426131/1000000)⟩⟩, ⟨.polynomial 86, [93, 16, 11], ⟨258, true, (202953/500000)⟩⟩, ⟨.polynomial 87, [26, 17, 13], ⟨128, true, (6931/20000)⟩⟩, ⟨.polynomial 94, [17, 89, 53], ⟨134, true, (446277/1000000)⟩⟩, ⟨.polynomial 89, [93, 10, 85], ⟨349, true, (225927/500000)⟩⟩, ⟨.polynomial 43, [24, 11, 82], ⟨359, true, (183943/500000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (183943/500000)⟩, ⟨349, true, (225927/500000)⟩, ⟨134, true, (446277/1000000)⟩, ⟨128, true, (6931/20000)⟩, ⟨258, true, (202953/500000)⟩, ⟨124, true, (426131/1000000)⟩, ⟨245, true, (22703/62500)⟩, ⟨239, true, (5478/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 44, [92, 57, 17], ⟨138, true, (16493/50000)⟩⟩, ⟨.polynomial 101, [29, 89, 87], ⟨145, true, (283941/1000000)⟩⟩, ⟨.polynomial 46, [26, 89, 84], ⟨489, true, (11179/31250)⟩⟩, ⟨.polynomial 102, [42], ⟨123, true, (66597/500000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (716059/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨145, false, (553723/1000000)⟩⟩, ⟨.polynomial 50, [41], ⟨135, false, (873157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 107, 30, 59, 53, 108, 101], ⟨368, true, (60987/500000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨135, false, (873157/1000000)⟩, ⟨145, false, (553723/1000000)⟩, ⟨134, false, (716059/1000000)⟩, ⟨123, true, (66597/500000)⟩, ⟨489, true, (11179/31250)⟩, ⟨145, true, (283941/1000000)⟩, ⟨138, true, (16493/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 29, 111, 60, 41, 13, 21], ⟨146, true, (203799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 30, 112, 61, 36, 52, 33], ⟨467, true, (176193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [89, 31, 113, 62, 18, 109, 7], ⟨469, true, (81429/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [90, 32, 114, 63, 25, 37, 93], ⟨679, true, (110697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 63, 57, 118, 116, 53, 97], ⟨169, true, (41951/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 38, 118, 62, 117, 54, 98], ⟨179, true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 6, 117, 120, 64, 62, 32], ⟨167, true, (83269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [78, 5, 111, 115, 123, 48, 65], ⟨16, true, (20043/200000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (20043/200000)⟩, ⟨167, true, (83269/500000)⟩, ⟨179, true, (124889/1000000)⟩, ⟨169, true, (41951/200000)⟩, ⟨679, true, (110697/1000000)⟩, ⟨469, true, (81429/200000)⟩, ⟨467, true, (176193/1000000)⟩, ⟨146, true, (203799/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [91, 5, 45, 116, 22, 105], ⟨456, true, (89301/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 8, 109, 37, 126, 28, 125], ⟨26, true, (65471/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 58, 110, 69, 82, 12], ⟨456, false, (39497/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 105, 67, 44, 128, 66, 127], ⟨27, true, (29879/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 106, 68, 45, 84, 15], ⟨347, false, (457371/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [90, 8, 112, 113, 115, 34, 18], ⟨468, true, (148461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [90, 8, 109, 110, 17, 91], ⟨137, false, (596151/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [91, 9, 110, 111, 1, 40, 38], ⟨678, true, (142963/1000000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (142963/1000000)⟩, ⟨137, false, (596151/1000000)⟩, ⟨468, true, (148461/1000000)⟩, ⟨347, false, (457371/1000000)⟩, ⟨27, true, (29879/125000)⟩, ⟨456, false, (39497/100000)⟩, ⟨26, true, (65471/500000)⟩, ⟨456, true, (89301/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨678, true, (142963/1000000)⟩, ⟨137, false, (596151/1000000)⟩, ⟨468, true, (148461/1000000)⟩, ⟨347, false, (457371/1000000)⟩, ⟨27, true, (29879/125000)⟩, ⟨456, false, (39497/100000)⟩, ⟨26, true, (65471/500000)⟩, ⟨456, true, (89301/500000)⟩, ⟨16, true, (20043/200000)⟩, ⟨167, true, (83269/500000)⟩, ⟨179, true, (124889/1000000)⟩, ⟨169, true, (41951/200000)⟩, ⟨679, true, (110697/1000000)⟩, ⟨469, true, (81429/200000)⟩, ⟨467, true, (176193/1000000)⟩, ⟨146, true, (203799/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (873157/1000000)⟩, ⟨134, false, (716059/1000000)⟩, ⟨123, true, (66597/500000)⟩, ⟨489, true, (11179/31250)⟩, ⟨145, true, (283941/1000000)⟩, ⟨138, true, (16493/50000)⟩, ⟨359, true, (183943/500000)⟩, ⟨349, true, (225927/500000)⟩, ⟨128, true, (6931/20000)⟩, ⟨258, true, (202953/500000)⟩, ⟨239, true, (5478/15625)⟩, ⟨45, true, (159933/500000)⟩, ⟨39, true, (97819/250000)⟩, ⟨379, true, (135309/1000000)⟩, ⟨148, true, (239757/1000000)⟩, ⟨568, true, (8459/40000)⟩, ⟨168, true, (114887/1000000)⟩, ⟨178, true, (208737/1000000)⟩, ⟨578, true, (116343/1000000)⟩, ⟨346, true, (75189/500000)⟩, ⟨268, true, (101431/1000000)⟩, ⟨69, true, (51319/250000)⟩, ⟨478, true, (10733/62500)⟩, ⟨357, true, (139577/1000000)⟩, ⟨47, true, (5157/40000)⟩, ⟨126, true, (16279/125000)⟩, ⟨18, true, (14971/125000)⟩, ⟨14, true, (13101/100000)⟩, ⟨345, true, (126843/1000000)⟩, ⟨248, true, (150639/1000000)⟩, ⟨139, true, (7871/20000)⟩, ⟨56, true, (68099/200000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 54, 56, 57, 59, 61, 65, 69, 70, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [54, 68, 73, 39, 44, 43, 90], ⟨17, true, (101567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 69, 74, 40, 37, 17, 78], ⟨367, true, (5221/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 36, 37, 74, 50, 10, 91], ⟨67, true, (3111/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 71, 72, 38, 96, 52, 32], ⟨37, true, (373793/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 72, 73, 39, 83, 26, 51], ⟨137, true, (48681/125000)⟩⟩, ⟨.polynomial 53, [9, 96, 88], ⟨25, true, (53129/125000)⟩⟩, ⟨.polynomial 55, [98, 95, 22], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 56, [98, 4, 77], ⟨56, true, (6831/20000)⟩⟩]
def state60 : List Endpoint := [⟨56, true, (6831/20000)⟩, ⟨38, true, (153987/500000)⟩, ⟨25, true, (53129/125000)⟩, ⟨137, true, (48681/125000)⟩, ⟨37, true, (373793/1000000)⟩, ⟨67, true, (3111/20000)⟩, ⟨367, true, (5221/50000)⟩, ⟨17, true, (101567/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [96, 90, 6], ⟨237, true, (14521/50000)⟩⟩, ⟨.polynomial 59, [95, 93, 16], ⟨245, true, (182301/500000)⟩⟩, ⟨.polynomial 105, [96, 52, 25], ⟨124, true, (427031/1000000)⟩⟩, ⟨.polynomial 60, [97, 93, 25], ⟨247, true, (362193/1000000)⟩⟩, ⟨.polynomial 62, [94, 49, 12], ⟨278, true, (168697/500000)⟩⟩, ⟨.polynomial 65, [91, 29, 46], ⟨138, true, (329861/1000000)⟩⟩, ⟨.polynomial 66, [92, 91, 25], ⟨139, true, (79151/200000)⟩⟩, ⟨.polynomial 67, [89, 88, 25], ⟨149, true, (310889/1000000)⟩⟩]
def state61 : List Endpoint := [⟨149, true, (310889/1000000)⟩, ⟨139, true, (79151/200000)⟩, ⟨138, true, (329861/1000000)⟩, ⟨278, true, (168697/500000)⟩, ⟨247, true, (362193/1000000)⟩, ⟨124, true, (427031/1000000)⟩, ⟨245, true, (182301/500000)⟩, ⟨237, true, (14521/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 68, [88, 86, 25], ⟨156, true, (176269/500000)⟩⟩, ⟨.polynomial 69, [87, 86, 29], ⟨569, true, (296697/1000000)⟩⟩, ⟨.polynomial 4, [105, 103, 45, 64, 76], ⟨234, true, (133891/1000000)⟩⟩, ⟨.polynomial 70, [64, 5, 99, 98, 37], ⟨358, true, (74283/500000)⟩⟩, ⟨.polynomial 90, [100, 5, 44, 6, 38], ⟨389, true, (259551/1000000)⟩⟩, ⟨.polynomial 108, [100, 19, 61, 99, 22], ⟨356, true, (143333/1000000)⟩⟩, ⟨.polynomial 71, [3, 98, 12, 102, 73], ⟨248, true, (75751/500000)⟩⟩, ⟨.polynomial 103, [13, 36, 109, 98, 85], ⟨456, true, (17923/100000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (17923/100000)⟩, ⟨248, true, (75751/500000)⟩, ⟨356, true, (143333/1000000)⟩, ⟨389, true, (259551/1000000)⟩, ⟨358, true, (74283/500000)⟩, ⟨234, true, (133891/1000000)⟩, ⟨569, true, (296697/1000000)⟩, ⟨156, true, (176269/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 106, [117, 100, 52, 4, 87], ⟨345, true, (127853/1000000)⟩⟩, ⟨.polynomial 104, [119, 20, 24, 44, 86], ⟨13, true, (27497/250000)⟩⟩, ⟨.polynomial 13, [120, 10, 116, 15, 86], ⟨14, true, (32859/250000)⟩⟩, ⟨.polynomial 96, [121, 61, 26, 52, 88], ⟨18, true, (60371/500000)⟩⟩, ⟨.polynomial 14, [2, 99, 118, 107, 84], ⟨15, true, (108363/1000000)⟩⟩, ⟨.polynomial 97, [115, 12, 113, 44, 34], ⟨126, true, (26199/200000)⟩⟩, ⟨.polynomial 74, [116, 12, 114, 43, 35], ⟨269, true, (165727/1000000)⟩⟩, ⟨.polynomial 98, [72, 114, 122, 19, 98], ⟨457, true, (49491/500000)⟩⟩]
def state63 : List Endpoint := [⟨457, true, (49491/500000)⟩, ⟨269, true, (165727/1000000)⟩, ⟨126, true, (26199/200000)⟩, ⟨15, true, (108363/1000000)⟩, ⟨18, true, (60371/500000)⟩, ⟨14, true, (32859/250000)⟩, ⟨13, true, (27497/250000)⟩, ⟨345, true, (127853/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨457, true, (49491/500000)⟩, ⟨269, true, (165727/1000000)⟩, ⟨126, true, (26199/200000)⟩, ⟨15, true, (108363/1000000)⟩, ⟨18, true, (60371/500000)⟩, ⟨14, true, (32859/250000)⟩, ⟨13, true, (27497/250000)⟩, ⟨345, true, (127853/1000000)⟩, ⟨456, true, (17923/100000)⟩, ⟨248, true, (75751/500000)⟩, ⟨356, true, (143333/1000000)⟩, ⟨389, true, (259551/1000000)⟩, ⟨358, true, (74283/500000)⟩, ⟨234, true, (133891/1000000)⟩, ⟨156, true, (176269/500000)⟩, ⟨139, true, (79151/200000)⟩, ⟨138, true, (329861/1000000)⟩, ⟨278, true, (168697/500000)⟩, ⟨247, true, (362193/1000000)⟩, ⟨124, true, (427031/1000000)⟩, ⟨237, true, (14521/50000)⟩, ⟨56, true, (6831/20000)⟩, ⟨38, true, (153987/500000)⟩, ⟨25, true, (53129/125000)⟩, ⟨137, true, (48681/125000)⟩, ⟨37, true, (373793/1000000)⟩, ⟨17, true, (101567/1000000)⟩, ⟨468, true, (148461/1000000)⟩, ⟨347, false, (457371/1000000)⟩, ⟨27, true, (29879/125000)⟩, ⟨26, true, (65471/500000)⟩, ⟨16, true, (20043/200000)⟩, ⟨179, true, (124889/1000000)⟩, ⟨169, true, (41951/200000)⟩, ⟨469, true, (81429/200000)⟩, ⟨146, true, (203799/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (873157/1000000)⟩, ⟨134, false, (716059/1000000)⟩, ⟨489, true, (11179/31250)⟩, ⟨145, true, (283941/1000000)⟩, ⟨359, true, (183943/500000)⟩, ⟨128, true, (6931/20000)⟩, ⟨258, true, (202953/500000)⟩, ⟨379, true, (135309/1000000)⟩, ⟨148, true, (239757/1000000)⟩, ⟨568, true, (8459/40000)⟩, ⟨69, true, (51319/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (192878049329/862812500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 34, 35, 36, 38, 40, 42, 43, 45, 47, 48, 49, 50, 52, 53, 55, 57, 58, 62, 63, 64, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 91, [29, 72, 26, 18, 59], ⟨47, true, (32621/250000)⟩⟩, ⟨.polynomial 99, [21, 72, 19, 45, 29], ⟨279, true, (41551/250000)⟩⟩, ⟨.polynomial 100, [22, 72, 83, 26, 61], ⟨357, true, (69897/500000)⟩⟩, ⟨.polynomial 15, [21, 69, 20, 74, 60], ⟨478, true, (172647/1000000)⟩⟩, ⟨.polynomial 20, [13, 51, 43, 34, 87, 91, 60], ⟨46, true, (508/3125)⟩⟩, ⟨.polynomial 75, [74, 95, 20, 26, 46, 36, 42], ⟨69, true, (41387/200000)⟩⟩, ⟨.polynomial 77, [80, 92, 18, 90, 84, 88, 55], ⟨268, true, (101681/1000000)⟩⟩, ⟨.polynomial 22, [16, 82, 46, 93, 90, 43, 63], ⟨346, true, (150609/1000000)⟩⟩]
def state64 : List Endpoint := [⟨346, true, (150609/1000000)⟩, ⟨268, true, (101681/1000000)⟩, ⟨69, true, (41387/200000)⟩, ⟨46, true, (508/3125)⟩, ⟨478, true, (172647/1000000)⟩, ⟨357, true, (69897/500000)⟩, ⟨279, true, (41551/250000)⟩, ⟨47, true, (32621/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 92, [89, 47, 25, 81, 51, 79, 68], ⟨578, true, (14603/125000)⟩⟩, ⟨.polynomial 93, [87, 41, 48, 33, 20, 81, 64], ⟨178, true, (13123/62500)⟩⟩, ⟨.polynomial 81, [87, 97, 13, 46, 16, 56, 73], ⟨168, true, (115253/1000000)⟩⟩, ⟨.polynomial 82, [18, 0, 51, 47, 88, 38, 49], ⟨568, true, (6651/31250)⟩⟩, ⟨.polynomial 83, [57, 87, 28, 46, 90, 45, 50], ⟨689, true, (245937/1000000)⟩⟩, ⟨.polynomial 32, [104, 45, 16, 57, 19, 80, 50], ⟨79, true, (127771/1000000)⟩⟩, ⟨.polynomial 33, [33, 80, 56, 85, 23, 46, 71], ⟨148, true, (60279/250000)⟩⟩, ⟨.polynomial 34, [92, 81, 31, 82, 27, 47, 66], ⟨379, true, (2118/15625)⟩⟩]
def state65 : List Endpoint := [⟨379, true, (2118/15625)⟩, ⟨148, true, (60279/250000)⟩, ⟨79, true, (127771/1000000)⟩, ⟨689, true, (245937/1000000)⟩, ⟨568, true, (6651/31250)⟩, ⟨168, true, (115253/1000000)⟩, ⟨178, true, (13123/62500)⟩, ⟨578, true, (14603/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 35, [46, 11, 100], ⟨24, true, (193251/500000)⟩⟩, ⟨.polynomial 84, [107, 11, 92], ⟨39, true, (78587/200000)⟩⟩, ⟨.polynomial 37, [17, 107, 18], ⟨45, true, (161233/500000)⟩⟩, ⟨.polynomial 38, [18, 5, 90], ⟨49, true, (70251/200000)⟩⟩, ⟨.polynomial 85, [106, 21, 95], ⟨239, true, (351727/1000000)⟩⟩, ⟨.polynomial 40, [105, 103, 29], ⟨245, true, (36523/100000)⟩⟩, ⟨.polynomial 107, [106, 24, 57], ⟨124, true, (213897/500000)⟩⟩, ⟨.polynomial 86, [105, 16, 11], ⟨258, true, (407513/1000000)⟩⟩]
def state66 : List Endpoint := [⟨258, true, (407513/1000000)⟩, ⟨124, true, (213897/500000)⟩, ⟨245, true, (36523/100000)⟩, ⟨239, true, (351727/1000000)⟩, ⟨49, true, (70251/200000)⟩, ⟨45, true, (161233/500000)⟩, ⟨39, true, (78587/200000)⟩, ⟨24, true, (193251/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [26, 17, 13], ⟨128, true, (347929/1000000)⟩⟩, ⟨.polynomial 94, [17, 101, 60], ⟨134, true, (27963/62500)⟩⟩, ⟨.polynomial 89, [105, 10, 97], ⟨349, true, (452097/1000000)⟩⟩, ⟨.polynomial 43, [24, 11, 94], ⟨359, true, (184173/500000)⟩⟩, ⟨.polynomial 44, [104, 64, 17], ⟨138, true, (330227/1000000)⟩⟩, ⟨.polynomial 101, [29, 101, 99], ⟨145, true, (142491/500000)⟩⟩, ⟨.polynomial 46, [26, 101, 96], ⟨489, true, (358647/1000000)⟩⟩, ⟨.polynomial 102, [44], ⟨123, true, (133891/1000000)⟩⟩]
def state67 : List Endpoint := [⟨123, true, (133891/1000000)⟩, ⟨489, true, (358647/1000000)⟩, ⟨145, true, (142491/500000)⟩, ⟨138, true, (330227/1000000)⟩, ⟨359, true, (184173/500000)⟩, ⟨349, true, (452097/1000000)⟩, ⟨134, true, (27963/62500)⟩, ⟨128, true, (347929/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨123, true, (133891/1000000)⟩, ⟨489, true, (358647/1000000)⟩, ⟨145, true, (142491/500000)⟩, ⟨138, true, (330227/1000000)⟩, ⟨359, true, (184173/500000)⟩, ⟨349, true, (452097/1000000)⟩, ⟨134, true, (27963/62500)⟩, ⟨128, true, (347929/1000000)⟩, ⟨258, true, (407513/1000000)⟩, ⟨124, true, (213897/500000)⟩, ⟨245, true, (36523/100000)⟩, ⟨239, true, (351727/1000000)⟩, ⟨49, true, (70251/200000)⟩, ⟨45, true, (161233/500000)⟩, ⟨39, true, (78587/200000)⟩, ⟨24, true, (193251/500000)⟩, ⟨379, true, (2118/15625)⟩, ⟨148, true, (60279/250000)⟩, ⟨79, true, (127771/1000000)⟩, ⟨689, true, (245937/1000000)⟩, ⟨568, true, (6651/31250)⟩, ⟨168, true, (115253/1000000)⟩, ⟨178, true, (13123/62500)⟩, ⟨578, true, (14603/125000)⟩, ⟨346, true, (150609/1000000)⟩, ⟨268, true, (101681/1000000)⟩, ⟨69, true, (41387/200000)⟩, ⟨478, true, (172647/1000000)⟩, ⟨357, true, (69897/500000)⟩, ⟨279, true, (41551/250000)⟩, ⟨47, true, (32621/250000)⟩, ⟨269, true, (165727/1000000)⟩, ⟨126, true, (26199/200000)⟩, ⟨18, true, (60371/500000)⟩, ⟨14, true, (32859/250000)⟩, ⟨345, true, (127853/1000000)⟩, ⟨248, true, (75751/500000)⟩, ⟨356, true, (143333/1000000)⟩, ⟨156, true, (176269/500000)⟩, ⟨139, true, (79151/200000)⟩, ⟨247, true, (362193/1000000)⟩, ⟨56, true, (6831/20000)⟩, ⟨38, true, (153987/500000)⟩, ⟨25, true, (53129/125000)⟩, ⟨137, true, (48681/125000)⟩, ⟨37, true, (373793/1000000)⟩, ⟨17, true, (101567/1000000)⟩, ⟨26, true, (65471/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 39, 41, 42, 46, 47, 50, 53, 54, 55, 56, 57, 58, 62, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 49, [2], ⟨134, false, (357509/500000)⟩⟩, ⟨.polynomial 49, [7], ⟨145, false, (34537/62500)⟩⟩, ⟨.polynomial 50, [37], ⟨135, false, (872147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 28, 90, 50, 37, 12, 20], ⟨146, true, (204709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 29, 91, 51, 34, 44, 31], ⟨467, true, (44449/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [70, 30, 92, 52, 17, 88, 6], ⟨469, true, (204329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [71, 31, 93, 53, 24, 35, 73], ⟨679, true, (55539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 44, 48, 97, 95, 46, 77], ⟨169, true, (6593/31250)⟩⟩]
def state68 : List Endpoint := [⟨169, true, (6593/31250)⟩, ⟨679, true, (55539/500000)⟩, ⟨469, true, (204329/500000)⟩, ⟨467, true, (44449/250000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨135, false, (872147/1000000)⟩, ⟨145, false, (34537/62500)⟩, ⟨134, false, (357509/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 36, 97, 53, 96, 47, 78], ⟨179, true, (125123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 57, 96, 99, 55, 53, 31], ⟨167, true, (167083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [59, 5, 90, 94, 102, 44, 56], ⟨16, true, (50161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [72, 5, 42, 95, 21, 85], ⟨456, true, (180153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 89, 36, 105, 27, 104], ⟨26, true, (65587/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 51, 90, 50, 63, 11], ⟨456, false, (393991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 85, 58, 42, 107, 57, 106], ⟨27, true, (48253/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [12, 86, 59, 43, 65, 14], ⟨347, false, (456131/1000000)⟩⟩]
def state69 : List Endpoint := [⟨347, false, (456131/1000000)⟩, ⟨27, true, (48253/200000)⟩, ⟨456, false, (393991/1000000)⟩, ⟨26, true, (65587/500000)⟩, ⟨456, true, (180153/1000000)⟩, ⟨16, true, (50161/500000)⟩, ⟨167, true, (167083/1000000)⟩, ⟨179, true, (125123/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 8, 92, 93, 95, 33, 17], ⟨468, true, (4649/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [71, 8, 89, 90, 16, 72], ⟨137, false, (595447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 9, 90, 91, 1, 39, 37], ⟨678, true, (71827/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [72, 86, 91, 46, 53, 52, 107], ⟨17, true, (12719/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 87, 92, 47, 44, 68, 96], ⟨367, true, (2089/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 43, 44, 92, 62, 10, 108], ⟨67, true, (39049/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [73, 89, 90, 45, 113, 64, 36], ⟨37, true, (93533/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 90, 91, 46, 101, 26, 62], ⟨137, true, (390119/1000000)⟩⟩]
def state70 : List Endpoint := [⟨137, true, (390119/1000000)⟩, ⟨37, true, (93533/250000)⟩, ⟨67, true, (39049/250000)⟩, ⟨367, true, (2089/20000)⟩, ⟨17, true, (12719/125000)⟩, ⟨678, true, (71827/500000)⟩, ⟨137, false, (595447/1000000)⟩, ⟨468, true, (4649/31250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [9, 113, 105], ⟨25, true, (85453/200000)⟩⟩, ⟨.polynomial 56, [114, 3, 94], ⟨56, true, (85549/250000)⟩⟩, ⟨.polynomial 95, [112, 106, 5], ⟨237, true, (5809/20000)⟩⟩, ⟨.polynomial 59, [111, 109, 15], ⟨245, true, (366153/1000000)⟩⟩, ⟨.polynomial 105, [112, 60, 24], ⟨124, true, (13397/31250)⟩⟩, ⟨.polynomial 60, [113, 109, 24], ⟨247, true, (90949/250000)⟩⟩, ⟨.polynomial 62, [110, 55, 11], ⟨278, true, (67667/200000)⟩⟩, ⟨.polynomial 66, [108, 107, 23], ⟨139, true, (24811/62500)⟩⟩]
def state71 : List Endpoint := [⟨139, true, (24811/62500)⟩, ⟨278, true, (67667/200000)⟩, ⟨247, true, (90949/250000)⟩, ⟨124, true, (13397/31250)⟩, ⟨245, true, (366153/1000000)⟩, ⟨237, true, (5809/20000)⟩, ⟨56, true, (85549/250000)⟩, ⟨25, true, (85453/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨139, true, (24811/62500)⟩, ⟨278, true, (67667/200000)⟩, ⟨247, true, (90949/250000)⟩, ⟨124, true, (13397/31250)⟩, ⟨245, true, (366153/1000000)⟩, ⟨237, true, (5809/20000)⟩, ⟨56, true, (85549/250000)⟩, ⟨25, true, (85453/200000)⟩, ⟨137, true, (390119/1000000)⟩, ⟨37, true, (93533/250000)⟩, ⟨367, true, (2089/20000)⟩, ⟨17, true, (12719/125000)⟩, ⟨137, false, (595447/1000000)⟩, ⟨468, true, (4649/31250)⟩, ⟨347, false, (456131/1000000)⟩, ⟨27, true, (48253/200000)⟩, ⟨456, false, (393991/1000000)⟩, ⟨26, true, (65587/500000)⟩, ⟨16, true, (50161/500000)⟩, ⟨167, true, (167083/1000000)⟩, ⟨179, true, (125123/1000000)⟩, ⟨169, true, (6593/31250)⟩, ⟨679, true, (55539/500000)⟩, ⟨469, true, (204329/500000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨135, false, (872147/1000000)⟩, ⟨134, false, (357509/500000)⟩, ⟨123, true, (133891/1000000)⟩, ⟨489, true, (358647/1000000)⟩, ⟨145, true, (142491/500000)⟩, ⟨138, true, (330227/1000000)⟩, ⟨359, true, (184173/500000)⟩, ⟨349, true, (452097/1000000)⟩, ⟨128, true, (347929/1000000)⟩, ⟨258, true, (407513/1000000)⟩, ⟨239, true, (351727/1000000)⟩, ⟨45, true, (161233/500000)⟩, ⟨379, true, (2118/15625)⟩, ⟨148, true, (60279/250000)⟩, ⟨568, true, (6651/31250)⟩, ⟨178, true, (13123/62500)⟩, ⟨69, true, (41387/200000)⟩, ⟨357, true, (69897/500000)⟩, ⟨47, true, (32621/250000)⟩, ⟨345, true, (127853/1000000)⟩, ⟨248, true, (75751/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 45, 48, 49, 52, 54, 58, 60, 62, 67, 68, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 67, [72, 71, 20], ⟨149, true, (311123/1000000)⟩⟩, ⟨.polynomial 68, [71, 69, 20], ⟨156, true, (353083/1000000)⟩⟩, ⟨.polynomial 69, [70, 69, 24], ⟨569, true, (148539/500000)⟩⟩, ⟨.polynomial 4, [87, 85, 38, 48, 59], ⟨234, true, (4201/31250)⟩⟩, ⟨.polynomial 70, [48, 34, 82, 81, 30], ⟨358, true, (74657/500000)⟩⟩, ⟨.polynomial 90, [83, 5, 37, 35, 31], ⟨389, true, (260431/1000000)⟩⟩, ⟨.polynomial 108, [83, 16, 48, 82, 18], ⟨356, true, (143571/1000000)⟩⟩, ⟨.polynomial 71, [3, 81, 11, 85, 56], ⟨248, true, (76069/500000)⟩⟩]
def state72 : List Endpoint := [⟨248, true, (76069/500000)⟩, ⟨356, true, (143571/1000000)⟩, ⟨389, true, (260431/1000000)⟩, ⟨358, true, (74657/500000)⟩, ⟨234, true, (4201/31250)⟩, ⟨569, true, (148539/500000)⟩, ⟨156, true, (353083/1000000)⟩, ⟨149, true, (311123/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 103, [12, 31, 91, 81, 68], ⟨456, true, (180583/1000000)⟩⟩, ⟨.polynomial 106, [99, 83, 45, 4, 70], ⟨345, true, (128569/1000000)⟩⟩, ⟨.polynomial 104, [101, 18, 21, 37, 69], ⟨13, true, (110337/1000000)⟩⟩, ⟨.polynomial 13, [102, 10, 98, 14, 69], ⟨14, true, (2059/15625)⟩⟩, ⟨.polynomial 96, [103, 52, 23, 45, 71], ⟨18, true, (121447/1000000)⟩⟩, ⟨.polynomial 14, [2, 82, 100, 90, 67], ⟨15, true, (10841/100000)⟩⟩, ⟨.polynomial 97, [97, 12, 95, 38, 30], ⟨126, true, (8229/62500)⟩⟩, ⟨.polynomial 74, [98, 12, 96, 38, 31], ⟨269, true, (83293/500000)⟩⟩]
def state73 : List Endpoint := [⟨269, true, (83293/500000)⟩, ⟨126, true, (8229/62500)⟩, ⟨15, true, (10841/100000)⟩, ⟨18, true, (121447/1000000)⟩, ⟨14, true, (2059/15625)⟩, ⟨13, true, (110337/1000000)⟩, ⟨345, true, (128569/1000000)⟩, ⟨456, true, (180583/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 98, [59, 96, 104, 18, 81], ⟨457, true, (4981/50000)⟩⟩, ⟨.polynomial 91, [32, 89, 28, 19, 76], ⟨47, true, (32863/250000)⟩⟩, ⟨.polynomial 99, [23, 89, 20, 55, 32], ⟨279, true, (167331/1000000)⟩⟩, ⟨.polynomial 100, [24, 89, 99, 27, 78], ⟨357, true, (69969/500000)⟩⟩, ⟨.polynomial 15, [22, 86, 21, 91, 77], ⟨478, true, (6931/40000)⟩⟩, ⟨.polynomial 20, [13, 62, 49, 38, 103, 107, 77], ⟨46, true, (163229/1000000)⟩⟩, ⟨.polynomial 75, [91, 111, 22, 28, 53, 40, 47], ⟨69, true, (52011/250000)⟩⟩, ⟨.polynomial 77, [97, 108, 18, 106, 101, 104, 72], ⟨268, true, (101909/1000000)⟩⟩]
def state74 : List Endpoint := [⟨268, true, (101909/1000000)⟩, ⟨69, true, (52011/250000)⟩, ⟨46, true, (163229/1000000)⟩, ⟨478, true, (6931/40000)⟩, ⟨357, true, (69969/500000)⟩, ⟨279, true, (167331/1000000)⟩, ⟨47, true, (32863/250000)⟩, ⟨457, true, (4981/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 22, [16, 99, 52, 109, 106, 71, 80], ⟨346, true, (75387/500000)⟩⟩, ⟨.polynomial 92, [105, 53, 26, 98, 59, 96, 85], ⟨578, true, (117191/1000000)⟩⟩, ⟨.polynomial 93, [104, 46, 54, 34, 20, 98, 81], ⟨178, true, (21081/100000)⟩⟩, ⟨.polynomial 81, [104, 113, 13, 74, 16, 66, 90], ⟨168, true, (23103/200000)⟩⟩, ⟨.polynomial 82, [18, 0, 57, 75, 105, 41, 54], ⟨568, true, (10689/50000)⟩⟩, ⟨.polynomial 83, [67, 104, 59, 52, 107, 50, 55], ⟨689, true, (123769/500000)⟩⟩, ⟨.polynomial 32, [120, 50, 16, 67, 19, 97, 55], ⟨79, true, (6409/50000)⟩⟩, ⟨.polynomial 33, [34, 97, 64, 102, 23, 51, 88], ⟨148, true, (9687/40000)⟩⟩]
def state75 : List Endpoint := [⟨148, true, (9687/40000)⟩, ⟨79, true, (6409/50000)⟩, ⟨689, true, (123769/500000)⟩, ⟨568, true, (10689/50000)⟩, ⟨168, true, (23103/200000)⟩, ⟨178, true, (21081/100000)⟩, ⟨578, true, (117191/1000000)⟩, ⟨346, true, (75387/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨148, true, (9687/40000)⟩, ⟨79, true, (6409/50000)⟩, ⟨689, true, (123769/500000)⟩, ⟨568, true, (10689/50000)⟩, ⟨168, true, (23103/200000)⟩, ⟨178, true, (21081/100000)⟩, ⟨578, true, (117191/1000000)⟩, ⟨346, true, (75387/500000)⟩, ⟨268, true, (101909/1000000)⟩, ⟨69, true, (52011/250000)⟩, ⟨46, true, (163229/1000000)⟩, ⟨478, true, (6931/40000)⟩, ⟨357, true, (69969/500000)⟩, ⟨279, true, (167331/1000000)⟩, ⟨47, true, (32863/250000)⟩, ⟨457, true, (4981/50000)⟩, ⟨269, true, (83293/500000)⟩, ⟨126, true, (8229/62500)⟩, ⟨18, true, (121447/1000000)⟩, ⟨14, true, (2059/15625)⟩, ⟨345, true, (128569/1000000)⟩, ⟨456, true, (180583/1000000)⟩, ⟨248, true, (76069/500000)⟩, ⟨356, true, (143571/1000000)⟩, ⟨358, true, (74657/500000)⟩, ⟨234, true, (4201/31250)⟩, ⟨156, true, (353083/1000000)⟩, ⟨139, true, (24811/62500)⟩, ⟨247, true, (90949/250000)⟩, ⟨56, true, (85549/250000)⟩, ⟨25, true, (85453/200000)⟩, ⟨137, true, (390119/1000000)⟩, ⟨37, true, (93533/250000)⟩, ⟨17, true, (12719/125000)⟩, ⟨26, true, (65587/500000)⟩, ⟨179, true, (125123/1000000)⟩, ⟨146, true, (204709/1000000)⟩, ⟨138, true, (330227/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 30, 32, 34, 38, 39, 40, 41, 43, 49, 52, 56, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 34, [68, 57, 37, 58, 24, 35, 43], ⟨379, true, (67873/500000)⟩⟩, ⟨.polynomial 35, [35, 11, 75], ⟨24, true, (387403/1000000)⟩⟩, ⟨.polynomial 84, [82, 11, 68], ⟨39, true, (98511/250000)⟩⟩, ⟨.polynomial 37, [17, 82, 18], ⟨45, true, (40509/125000)⟩⟩, ⟨.polynomial 38, [18, 5, 66], ⟨49, true, (44079/125000)⟩⟩, ⟨.polynomial 85, [81, 21, 71], ⟨239, true, (176293/500000)⟩⟩, ⟨.polynomial 40, [80, 78, 27], ⟨245, true, (366583/1000000)⟩⟩, ⟨.polynomial 107, [81, 24, 43], ⟨124, true, (429373/1000000)⟩⟩]
def state76 : List Endpoint := [⟨124, true, (429373/1000000)⟩, ⟨245, true, (366583/1000000)⟩, ⟨239, true, (176293/500000)⟩, ⟨49, true, (44079/125000)⟩, ⟨45, true, (40509/125000)⟩, ⟨39, true, (98511/250000)⟩, ⟨24, true, (387403/1000000)⟩, ⟨379, true, (67873/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 86, [80, 16, 11], ⟨258, true, (408689/1000000)⟩⟩, ⟨.polynomial 87, [26, 17, 13], ⟨128, true, (10909/31250)⟩⟩, ⟨.polynomial 94, [17, 77, 46], ⟨134, true, (448483/1000000)⟩⟩, ⟨.polynomial 44, [78, 50, 15], ⟨138, true, (330489/1000000)⟩⟩, ⟨.polynomial 101, [27, 75, 73], ⟨145, true, (14281/50000)⟩⟩, ⟨.polynomial 46, [24, 75, 70], ⟨489, true, (14371/40000)⟩⟩, ⟨.polynomial 102, [39], ⟨123, true, (4201/31250)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (35719/50000)⟩⟩]
def state77 : List Endpoint := [⟨134, false, (35719/50000)⟩, ⟨123, true, (4201/31250)⟩, ⟨489, true, (14371/40000)⟩, ⟨145, true, (14281/50000)⟩, ⟨138, true, (330489/1000000)⟩, ⟨134, true, (448483/1000000)⟩, ⟨128, true, (10909/31250)⟩, ⟨258, true, (408689/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 49, [5], ⟨145, false, (551517/1000000)⟩⟩, ⟨.polynomial 50, [37], ⟨135, false, (871431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 26, 95, 52, 37, 10, 18], ⟨146, true, (10273/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 27, 96, 53, 33, 47, 30], ⟨467, true, (178807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [75, 28, 97, 54, 15, 93, 6], ⟨469, true, (409643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [76, 29, 98, 55, 22, 34, 78], ⟨679, true, (27837/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 45, 51, 102, 100, 49, 82], ⟨169, true, (52919/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 35, 102, 55, 101, 50, 83], ⟨179, true, (125253/1000000)⟩⟩]
def state78 : List Endpoint := [⟨179, true, (125253/1000000)⟩, ⟨169, true, (52919/250000)⟩, ⟨679, true, (27837/250000)⟩, ⟨469, true, (409643/1000000)⟩, ⟨467, true, (178807/1000000)⟩, ⟨146, true, (10273/50000)⟩, ⟨135, false, (871431/1000000)⟩, ⟨145, false, (551517/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [77, 63, 101, 104, 57, 55, 29], ⟨167, true, (167457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [65, 5, 95, 99, 107, 44, 58], ⟨16, true, (100403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [77, 5, 42, 100, 19, 90], ⟨456, true, (36239/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 94, 34, 110, 25, 109], ⟨26, true, (65663/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 54, 95, 51, 69, 11], ⟨456, false, (393181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 90, 60, 41, 112, 59, 111], ⟨27, true, (121321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [12, 91, 61, 42, 71, 14], ⟨347, false, (455319/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [77, 8, 97, 98, 100, 31, 17], ⟨468, true, (29799/200000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (29799/200000)⟩, ⟨347, false, (455319/1000000)⟩, ⟨27, true, (121321/500000)⟩, ⟨456, false, (393181/1000000)⟩, ⟨26, true, (65663/500000)⟩, ⟨456, true, (36239/200000)⟩, ⟨16, true, (100403/1000000)⟩, ⟨167, true, (167457/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [77, 8, 94, 95, 16, 78], ⟨137, false, (119003/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 9, 95, 96, 1, 37, 35], ⟨678, true, (36033/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 91, 96, 45, 53, 52, 112], ⟨17, true, (10189/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [79, 92, 97, 46, 42, 74, 101], ⟨367, true, (13059/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [79, 41, 42, 97, 65, 10, 113], ⟨67, true, (78311/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [79, 94, 95, 43, 118, 75, 34], ⟨37, true, (93591/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 95, 96, 44, 106, 26, 65], ⟨137, true, (390543/1000000)⟩⟩, ⟨.polynomial 56, [118, 2, 98], ⟨56, true, (171311/500000)⟩⟩]
def state80 : List Endpoint := [⟨56, true, (171311/500000)⟩, ⟨137, true, (390543/1000000)⟩, ⟨37, true, (93591/250000)⟩, ⟨67, true, (78311/500000)⟩, ⟨367, true, (13059/125000)⟩, ⟨17, true, (10189/100000)⟩, ⟨678, true, (36033/250000)⟩, ⟨137, false, (119003/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨56, true, (171311/500000)⟩, ⟨137, true, (390543/1000000)⟩, ⟨37, true, (93591/250000)⟩, ⟨367, true, (13059/125000)⟩, ⟨17, true, (10189/100000)⟩, ⟨678, true, (36033/250000)⟩, ⟨137, false, (119003/200000)⟩, ⟨468, true, (29799/200000)⟩, ⟨347, false, (455319/1000000)⟩, ⟨27, true, (121321/500000)⟩, ⟨456, false, (393181/1000000)⟩, ⟨26, true, (65663/500000)⟩, ⟨456, true, (36239/200000)⟩, ⟨167, true, (167457/1000000)⟩, ⟨179, true, (125253/1000000)⟩, ⟨169, true, (52919/250000)⟩, ⟨679, true, (27837/250000)⟩, ⟨469, true, (409643/1000000)⟩, ⟨467, true, (178807/1000000)⟩, ⟨146, true, (10273/50000)⟩, ⟨135, false, (871431/1000000)⟩, ⟨134, false, (35719/50000)⟩, ⟨123, true, (4201/31250)⟩, ⟨489, true, (14371/40000)⟩, ⟨145, true, (14281/50000)⟩, ⟨138, true, (330489/1000000)⟩, ⟨128, true, (10909/31250)⟩, ⟨258, true, (408689/1000000)⟩, ⟨239, true, (176293/500000)⟩, ⟨45, true, (40509/125000)⟩, ⟨379, true, (67873/500000)⟩, ⟨148, true, (9687/40000)⟩, ⟨568, true, (10689/50000)⟩, ⟨178, true, (21081/100000)⟩, ⟨268, true, (101909/1000000)⟩, ⟨69, true, (52011/250000)⟩, ⟨357, true, (69969/500000)⟩, ⟨47, true, (32863/250000)⟩, ⟨126, true, (8229/62500)⟩, ⟨345, true, (128569/1000000)⟩, ⟨248, true, (76069/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨27, false, (115819827/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 34, 36, 39, 40, 43, 45, 48, 49, 52, 54, 57, 60, 62, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 95, [76, 70, 3], ⟨237, true, (36309/125000)⟩⟩, ⟨.polynomial 59, [75, 73, 13], ⟨245, true, (73439/200000)⟩⟩, ⟨.polynomial 105, [76, 40, 21], ⟨124, true, (107531/250000)⟩⟩, ⟨.polynomial 60, [77, 73, 21], ⟨247, true, (364807/1000000)⟩⟩, ⟨.polynomial 62, [74, 38, 9], ⟨278, true, (339041/1000000)⟩⟩, ⟨.polynomial 66, [72, 71, 20], ⟨139, true, (99419/250000)⟩⟩, ⟨.polynomial 67, [69, 68, 20], ⟨149, true, (311253/1000000)⟩⟩, ⟨.polynomial 68, [68, 66, 20], ⟨156, true, (353457/1000000)⟩⟩]
def state81 : List Endpoint := [⟨156, true, (353457/1000000)⟩, ⟨149, true, (311253/1000000)⟩, ⟨139, true, (99419/250000)⟩, ⟨278, true, (339041/1000000)⟩, ⟨247, true, (364807/1000000)⟩, ⟨124, true, (107531/250000)⟩, ⟨245, true, (73439/200000)⟩, ⟨237, true, (36309/125000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 69, [67, 66, 24], ⟨569, true, (74337/250000)⟩⟩, ⟨.polynomial 4, [84, 82, 37, 49, 57], ⟨234, true, (33709/250000)⟩⟩, ⟨.polynomial 70, [49, 35, 79, 78, 31], ⟨358, true, (5993/40000)⟩⟩, ⟨.polynomial 108, [79, 14, 47, 78, 17], ⟨356, true, (143723/1000000)⟩⟩, ⟨.polynomial 71, [2, 77, 10, 81, 54], ⟨248, true, (76289/500000)⟩⟩, ⟨.polynomial 103, [11, 30, 87, 77, 65], ⟨456, true, (181481/1000000)⟩⟩, ⟨.polynomial 106, [95, 79, 43, 3, 67], ⟨345, true, (16129/125000)⟩⟩, ⟨.polynomial 104, [97, 16, 19, 37, 66], ⟨13, true, (110587/1000000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (110587/1000000)⟩, ⟨345, true, (16129/125000)⟩, ⟨456, true, (181481/1000000)⟩, ⟨248, true, (76289/500000)⟩, ⟨356, true, (143723/1000000)⟩, ⟨358, true, (5993/40000)⟩, ⟨234, true, (33709/250000)⟩, ⟨569, true, (74337/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 13, [98, 9, 94, 13, 66], ⟨14, true, (33013/250000)⟩⟩, ⟨.polynomial 96, [99, 50, 21, 43, 68], ⟨18, true, (121987/1000000)⟩⟩, ⟨.polynomial 14, [2, 78, 96, 86, 65], ⟨15, true, (27111/250000)⟩⟩, ⟨.polynomial 97, [93, 11, 91, 38, 29], ⟨126, true, (132201/1000000)⟩⟩, ⟨.polynomial 74, [94, 11, 92, 37, 30], ⟨269, true, (83613/500000)⟩⟩, ⟨.polynomial 98, [58, 92, 100, 17, 77], ⟨457, true, (50009/500000)⟩⟩, ⟨.polynomial 91, [31, 85, 26, 18, 73], ⟨47, true, (66037/500000)⟩⟩, ⟨.polynomial 99, [22, 85, 19, 53, 31], ⟨279, true, (16809/100000)⟩⟩]
def state83 : List Endpoint := [⟨279, true, (16809/100000)⟩, ⟨47, true, (66037/500000)⟩, ⟨457, true, (50009/500000)⟩, ⟨269, true, (83613/500000)⟩, ⟨126, true, (132201/1000000)⟩, ⟨15, true, (27111/250000)⟩, ⟨18, true, (121987/1000000)⟩, ⟨14, true, (33013/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 100, [23, 85, 95, 25, 75], ⟨357, true, (14003/100000)⟩⟩, ⟨.polynomial 15, [21, 82, 20, 87, 74], ⟨478, true, (173699/1000000)⟩⟩, ⟨.polynomial 20, [13, 61, 49, 37, 99, 103, 74], ⟨46, true, (81841/500000)⟩⟩, ⟨.polynomial 77, [92, 103, 16, 101, 96, 99, 69], ⟨268, true, (6379/62500)⟩⟩, ⟨.polynomial 22, [15, 94, 51, 104, 101, 69, 76], ⟨346, true, (150887/1000000)⟩⟩, ⟨.polynomial 92, [100, 52, 24, 93, 56, 91, 81], ⟨578, true, (58729/500000)⟩⟩, ⟨.polynomial 81, [98, 107, 11, 71, 14, 62, 84], ⟨168, true, (1157/10000)⟩⟩, ⟨.polynomial 82, [16, 0, 55, 72, 99, 38, 52], ⟨568, true, (214409/1000000)⟩⟩]
def state84 : List Endpoint := [⟨568, true, (214409/1000000)⟩, ⟨168, true, (1157/10000)⟩, ⟨578, true, (58729/500000)⟩, ⟨346, true, (150887/1000000)⟩, ⟨268, true, (6379/62500)⟩, ⟨46, true, (81841/500000)⟩, ⟨478, true, (173699/1000000)⟩, ⟨357, true, (14003/100000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨568, true, (214409/1000000)⟩, ⟨168, true, (1157/10000)⟩, ⟨578, true, (58729/500000)⟩, ⟨346, true, (150887/1000000)⟩, ⟨268, true, (6379/62500)⟩, ⟨46, true, (81841/500000)⟩, ⟨478, true, (173699/1000000)⟩, ⟨357, true, (14003/100000)⟩, ⟨279, true, (16809/100000)⟩, ⟨47, true, (66037/500000)⟩, ⟨457, true, (50009/500000)⟩, ⟨269, true, (83613/500000)⟩, ⟨126, true, (132201/1000000)⟩, ⟨15, true, (27111/250000)⟩, ⟨18, true, (121987/1000000)⟩, ⟨14, true, (33013/250000)⟩, ⟨13, true, (110587/1000000)⟩, ⟨345, true, (16129/125000)⟩, ⟨456, true, (181481/1000000)⟩, ⟨248, true, (76289/500000)⟩, ⟨356, true, (143723/1000000)⟩, ⟨358, true, (5993/40000)⟩, ⟨234, true, (33709/250000)⟩, ⟨156, true, (353457/1000000)⟩, ⟨139, true, (99419/250000)⟩, ⟨247, true, (364807/1000000)⟩, ⟨124, true, (107531/250000)⟩, ⟨56, true, (171311/500000)⟩, ⟨137, true, (390543/1000000)⟩, ⟨37, true, (93591/250000)⟩, ⟨26, true, (65663/500000)⟩, ⟨179, true, (125253/1000000)⟩, ⟨169, true, (52919/250000)⟩, ⟨469, true, (409643/1000000)⟩, ⟨146, true, (10273/50000)⟩, ⟨135, false, (871431/1000000)⟩, ⟨134, false, (35719/50000)⟩, ⟨138, true, (330489/1000000)⟩, ⟨128, true, (10909/31250)⟩, ⟨379, true, (67873/500000)⟩, ⟨148, true, (9687/40000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 32, 33, 34, 43, 46, 47, 49, 51, 52, 53, 57, 58, 62, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 83, [40, 63, 37, 33, 66, 32, 36], ⟨689, true, (124297/500000)⟩⟩, ⟨.polynomial 32, [79, 32, 14, 40, 17, 56, 36], ⟨79, true, (25689/200000)⟩⟩, ⟨.polynomial 33, [28, 56, 40, 61, 21, 33, 51], ⟨148, true, (24301/100000)⟩⟩, ⟨.polynomial 34, [68, 57, 40, 58, 24, 34, 47], ⟨379, true, (67937/500000)⟩⟩, ⟨.polynomial 35, [34, 9, 75], ⟨24, true, (48501/125000)⟩⟩, ⟨.polynomial 38, [14, 3, 64], ⟨49, true, (353519/1000000)⟩⟩, ⟨.polynomial 85, [79, 17, 69], ⟨239, true, (176613/500000)⟩⟩, ⟨.polynomial 40, [78, 76, 25], ⟨245, true, (367481/1000000)⟩⟩]
def state85 : List Endpoint := [⟨245, true, (367481/1000000)⟩, ⟨239, true, (176613/500000)⟩, ⟨49, true, (353519/1000000)⟩, ⟨24, true, (48501/125000)⟩, ⟨379, true, (67937/500000)⟩, ⟨148, true, (24301/100000)⟩, ⟨79, true, (25689/200000)⟩, ⟨689, true, (124297/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 107, [79, 20, 42], ⟨124, true, (430661/1000000)⟩⟩, ⟨.polynomial 86, [78, 13, 9], ⟨258, true, (409473/1000000)⟩⟩, ⟨.polynomial 94, [13, 74, 44], ⟨134, true, (449347/1000000)⟩⟩, ⟨.polynomial 44, [75, 52, 12], ⟨138, true, (165337/500000)⟩⟩, ⟨.polynomial 101, [22, 72, 70], ⟨145, true, (143009/500000)⟩⟩, ⟨.polynomial 46, [19, 72, 67], ⟨489, true, (359699/1000000)⟩⟩, ⟨.polynomial 102, [36], ⟨123, true, (33709/250000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (356991/500000)⟩⟩]
def state86 : List Endpoint := [⟨134, false, (356991/500000)⟩, ⟨123, true, (33709/250000)⟩, ⟨489, true, (359699/1000000)⟩, ⟨145, true, (143009/500000)⟩, ⟨138, true, (165337/500000)⟩, ⟨134, true, (449347/1000000)⟩, ⟨258, true, (409473/1000000)⟩, ⟨124, true, (430661/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 49, [5], ⟨145, false, (550653/1000000)⟩⟩, ⟨.polynomial 50, [34], ⟨135, false, (108871/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 22, 92, 48, 33, 9, 15], ⟨146, true, (103029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 23, 93, 49, 28, 44, 25], ⟨467, true, (89729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [73, 24, 94, 50, 14, 90, 6], ⟨469, true, (410281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [74, 25, 95, 51, 19, 29, 75], ⟨679, true, (13941/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 42, 49, 99, 97, 46, 79], ⟨169, true, (106049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 30, 99, 52, 98, 47, 80], ⟨179, true, (125327/1000000)⟩⟩]
def state87 : List Endpoint := [⟨179, true, (125327/1000000)⟩, ⟨169, true, (106049/500000)⟩, ⟨679, true, (13941/125000)⟩, ⟨469, true, (410281/1000000)⟩, ⟨467, true, (89729/500000)⟩, ⟨146, true, (103029/500000)⟩, ⟨135, false, (108871/125000)⟩, ⟨145, false, (550653/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨179, true, (125327/1000000)⟩, ⟨169, true, (106049/500000)⟩, ⟨679, true, (13941/125000)⟩, ⟨469, true, (410281/1000000)⟩, ⟨467, true, (89729/500000)⟩, ⟨146, true, (103029/500000)⟩, ⟨135, false, (108871/125000)⟩, ⟨145, false, (550653/1000000)⟩, ⟨134, false, (356991/500000)⟩, ⟨123, true, (33709/250000)⟩, ⟨489, true, (359699/1000000)⟩, ⟨138, true, (165337/500000)⟩, ⟨258, true, (409473/1000000)⟩, ⟨245, true, (367481/1000000)⟩, ⟨239, true, (176613/500000)⟩, ⟨24, true, (48501/125000)⟩, ⟨379, true, (67937/500000)⟩, ⟨148, true, (24301/100000)⟩, ⟨689, true, (124297/500000)⟩, ⟨568, true, (214409/1000000)⟩, ⟨168, true, (1157/10000)⟩, ⟨578, true, (58729/500000)⟩, ⟨346, true, (150887/1000000)⟩, ⟨268, true, (6379/62500)⟩, ⟨478, true, (173699/1000000)⟩, ⟨357, true, (14003/100000)⟩, ⟨269, true, (83613/500000)⟩, ⟨18, true, (121987/1000000)⟩, ⟨14, true, (33013/250000)⟩, ⟨345, true, (16129/125000)⟩, ⟨248, true, (76289/500000)⟩, ⟨356, true, (143723/1000000)⟩, ⟨156, true, (353457/1000000)⟩, ⟨139, true, (99419/250000)⟩, ⟨137, true, (390543/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨127, false, (6243876677381/13805000000000)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 35, 38, 39, 41, 43, 44, 47, 48, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [45, 3, 26, 65, 13, 55], ⟨456, true, (181883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 59, 23, 73, 16, 72], ⟨26, true, (65713/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [8, 34, 60, 33, 38, 9], ⟨456, false, (392571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [9, 55, 37, 28, 39, 11], ⟨347, false, (227403/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 5, 61, 62, 64, 21, 14], ⟨468, true, (29833/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 5, 58, 59, 0, 25, 23], ⟨678, true, (144459/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [45, 54, 59, 30, 34, 33, 75], ⟨17, true, (50999/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 55, 60, 31, 29, 42, 64], ⟨367, true, (104487/1000000)⟩⟩]
def state88 : List Endpoint := [⟨367, true, (104487/1000000)⟩, ⟨17, true, (50999/500000)⟩, ⟨678, true, (144459/1000000)⟩, ⟨468, true, (29833/200000)⟩, ⟨347, false, (227403/500000)⟩, ⟨456, false, (392571/1000000)⟩, ⟨26, true, (65713/500000)⟩, ⟨456, true, (181883/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 56, 57, 29, 67, 19, 41], ⟨137, true, (12213/31250)⟩⟩, ⟨.polynomial 95, [76, 70, 1], ⟨237, true, (290487/1000000)⟩⟩, ⟨.polynomial 59, [75, 73, 9], ⟨245, true, (367883/1000000)⟩⟩, ⟨.polynomial 60, [76, 72, 15], ⟨247, true, (182729/500000)⟩⟩, ⟨.polynomial 62, [73, 35, 6], ⟨278, true, (339523/1000000)⟩⟩, ⟨.polynomial 66, [71, 70, 14], ⟨139, true, (199049/500000)⟩⟩, ⟨.polynomial 67, [68, 67, 14], ⟨149, true, (311327/1000000)⟩⟩, ⟨.polynomial 69, [65, 64, 17], ⟨569, true, (37191/125000)⟩⟩]
def state89 : List Endpoint := [⟨569, true, (37191/125000)⟩, ⟨149, true, (311327/1000000)⟩, ⟨139, true, (199049/500000)⟩, ⟨278, true, (339523/1000000)⟩, ⟨247, true, (182729/500000)⟩, ⟨245, true, (367883/1000000)⟩, ⟨237, true, (290487/1000000)⟩, ⟨137, true, (12213/31250)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 4, [82, 80, 30, 46, 58], ⟨234, true, (1081/8000)⟩⟩, ⟨.polynomial 70, [46, 28, 77, 76, 25], ⟨358, true, (150157/1000000)⟩⟩, ⟨.polynomial 71, [1, 74, 7, 78, 54], ⟨248, true, (76437/500000)⟩⟩, ⟨.polynomial 104, [90, 10, 12, 28, 63], ⟨13, true, (55383/500000)⟩⟩, ⟨.polynomial 14, [0, 71, 89, 79, 61], ⟨15, true, (27117/250000)⟩⟩, ⟨.polynomial 74, [86, 5, 84, 24, 18], ⟨269, true, (167679/1000000)⟩⟩, ⟨.polynomial 99, [12, 75, 10, 38, 18], ⟨279, true, (8429/50000)⟩⟩, ⟨.polynomial 100, [13, 75, 85, 14, 67], ⟨357, true, (140089/1000000)⟩⟩]
def state90 : List Endpoint := [⟨357, true, (140089/1000000)⟩, ⟨279, true, (8429/50000)⟩, ⟨269, true, (167679/1000000)⟩, ⟨15, true, (27117/250000)⟩, ⟨13, true, (55383/500000)⟩, ⟨248, true, (76437/500000)⟩, ⟨358, true, (150157/1000000)⟩, ⟨234, true, (1081/8000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨357, true, (140089/1000000)⟩, ⟨279, true, (8429/50000)⟩, ⟨269, true, (167679/1000000)⟩, ⟨15, true, (27117/250000)⟩, ⟨13, true, (55383/500000)⟩, ⟨248, true, (76437/500000)⟩, ⟨358, true, (150157/1000000)⟩, ⟨149, true, (311327/1000000)⟩, ⟨139, true, (199049/500000)⟩, ⟨278, true, (339523/1000000)⟩, ⟨247, true, (182729/500000)⟩, ⟨26, true, (65713/500000)⟩, ⟨179, true, (125327/1000000)⟩, ⟨135, false, (108871/125000)⟩, ⟨489, true, (359699/1000000)⟩, ⟨138, true, (165337/500000)⟩, ⟨258, true, (409473/1000000)⟩, ⟨379, true, (67937/500000)⟩, ⟨568, true, (214409/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (1477943/3921875)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 22, 24, 30, 34, 35, 36, 40, 43, 59, 60, 61, 62, 63, 66, 67, 69, 70, 71, 72, 73, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 15, [10, 29, 9, 32, 25], ⟨478, true, (86989/500000)⟩⟩, ⟨.polynomial 77, [35, 45, 7, 43, 39, 41, 21], ⟨268, true, (20433/200000)⟩⟩, ⟨.polynomial 22, [7, 37, 16, 46, 43, 21, 26], ⟨346, true, (37741/250000)⟩⟩, ⟨.polynomial 92, [42, 17, 12, 36, 19, 35, 29], ⟨578, true, (117637/1000000)⟩⟩, ⟨.polynomial 81, [41, 49, 7, 23, 8, 22, 31], ⟨168, true, (57913/500000)⟩⟩, ⟨.polynomial 32, [52, 17, 8, 22, 9, 35, 18], ⟨79, true, (128611/1000000)⟩⟩, ⟨.polynomial 34, [43, 35, 21, 36, 12, 18, 28], ⟨379, true, (135957/1000000)⟩⟩, ⟨.polynomial 85, [51, 9, 42], ⟨239, true, (353679/1000000)⟩⟩]
def state91 : List Endpoint := [⟨239, true, (353679/1000000)⟩, ⟨379, true, (135957/1000000)⟩, ⟨79, true, (128611/1000000)⟩, ⟨168, true, (57913/500000)⟩, ⟨578, true, (117637/1000000)⟩, ⟨346, true, (37741/250000)⟩, ⟨268, true, (20433/200000)⟩, ⟨478, true, (86989/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 42, [47, 9, 38], ⟨259, true, (17729/50000)⟩⟩, ⟨.polynomial 43, [9, 2, 39], ⟨359, true, (184523/500000)⟩⟩, ⟨.polynomial 44, [46, 29, 5], ⟨138, true, (827/2500)⟩⟩, ⟨.polynomial 46, [10, 43, 40], ⟨489, true, (179989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [40, 10, 57, 23, 6, 13, 41], ⟨679, true, (27911/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [36, 42, 45, 12, 10, 32, 48], ⟨367, true, (104497/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 43, 44, 10, 51, 3, 22], ⟨137, true, (390993/1000000)⟩⟩]
def state92 : List Endpoint := [⟨137, true, (390993/1000000)⟩, ⟨367, true, (104497/1000000)⟩, ⟨679, true, (27911/250000)⟩, ⟨489, true, (179989/500000)⟩, ⟨138, true, (827/2500)⟩, ⟨359, true, (184523/500000)⟩, ⟨259, true, (17729/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-353679/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-17729/50000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-184523/500000),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-179989/500000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-311327/1000000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-390993/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-104497/1000000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-27911/250000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-167679/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-8429/50000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-135957/1000000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (353679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((353679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (17729/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((17729/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (184523/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((184523/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (179989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((179989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (311327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((311327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (390993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((390993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (104497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((104497/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (27911/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((27911/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (167679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((167679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (8429/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((8429/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (135957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((135957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((24933/200000),(57379/100000)), ((127191/1000000),(51951/100000)), ((480679/1000000),(872809/1000000)), ((42621/100000),(427923/500000)), ((234277/500000),(872809/1000000)), ((53253/125000),(427923/500000)), ((294679/1000000),(693413/1000000)), ((24933/200000),(459029/1000000)), ((14779/50000),(7818/15625)), ((629041/1000000),(840579/1000000)), ((664747/1000000),1), ((24933/200000),(62437/125000)), ((127191/1000000),(190629/500000)), ((744377/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(8169/15625)), ((7456/15625),(220/251)), ((23343/55000),(220/251)), ((46199/100000),(220/251)), ((23343/55000),(220/251)), ((56653/200000),(36681/50000)), ((31/251),(237349/500000)), ((131037/500000),(7818/15625)), ((628223/1000000),(220/251)), ((328479/500000),1), ((31/251),(51413/100000)), ((31/251),(507449/1000000)), ((147149/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(8169/15625)⟩, ⟨0,2,true,(7456/15625)⟩, ⟨1,4,true,(46199/100000)⟩, ⟨2,10,true,(328479/500000)⟩, ⟨3,12,false,(507449/1000000)⟩, ⟨4,11,false,(51413/100000)⟩, ⟨5,13,true,(147149/200000)⟩, ⟨6,9,true,(628223/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(8169/15625)), ((7456/15625),(220/251)), ((23343/55000),(220/251)), ((23101/50000),(220/251)), ((23343/55000),(220/251)), ((18199/62500),(698167/1000000)), ((31/251),(464689/1000000)), ((58417/200000),(7818/15625)), ((628223/1000000),(211623/250000)), ((328479/500000),1), ((31/251),(51413/100000)), ((31/251),(388951/1000000)), ((147149/200000),1)]
def cutGroup1 : List Cut := [⟨7,9,false,(211623/250000)⟩, ⟨8,6,false,(698167/1000000)⟩, ⟨9,12,false,(439059/1000000)⟩, ⟨10,6,true,(18199/62500)⟩, ⟨11,8,true,(58417/200000)⟩, ⟨12,7,false,(464689/1000000)⟩, ⟨13,12,false,(388951/1000000)⟩, ⟨1,4,true,(23101/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((126811/1000000),(8169/15625)), ((7456/15625),(873189/1000000)), ((23343/55000),(10711/12500)), ((23101/50000),(873189/1000000)), ((23343/55000),(10711/12500)), ((18199/62500),(698167/1000000)), ((31/251),(464689/1000000)), ((58417/200000),(7818/15625)), ((628223/1000000),(13226/15625)), ((328479/500000),1), ((31/251),(51413/100000)), ((126811/1000000),(77787/200000)), ((147149/200000),1)]
def cutGroup2 : List Cut := [⟨5,5,false,(10711/12500)⟩, ⟨7,9,false,(13226/15625)⟩, ⟨13,12,false,(77787/200000)⟩, ⟨14,3,false,(10711/12500)⟩, ⟨15,2,false,(873189/1000000)⟩, ⟨16,4,false,(873189/1000000)⟩, ⟨17,12,true,(126811/1000000)⟩, ⟨18,1,true,(126811/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124601/1000000),(71747/125000)), ((127/1000),(51951/100000)), ((480679/1000000),(873189/1000000)), ((53253/125000),(10711/12500)), ((23101/50000),(873189/1000000)), ((23343/55000),(10711/12500)), ((18199/62500),(698167/1000000)), ((31/251),(464689/1000000)), ((58417/200000),(7818/15625)), ((628223/1000000),(13226/15625)), ((328479/500000),1), ((124633/1000000),(51413/100000)), ((127/1000),(77787/200000)), ((147149/200000),1)]
def cutGroup3 : List Cut := [⟨19,3,true,(53253/125000)⟩, ⟨20,0,false,(71747/125000)⟩, ⟨21,0,true,(124601/1000000)⟩, ⟨22,1,true,(127/1000)⟩, ⟨23,12,true,(127/1000)⟩, ⟨24,11,true,(124633/1000000)⟩, ⟨0,1,false,(51951/100000)⟩, ⟨0,2,true,(480679/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124601/1000000),(71747/125000)), ((127/1000),(51951/100000)), ((480679/1000000),(436497/500000)), ((53253/125000),(10711/12500)), ((234277/500000),(873189/1000000)), ((23343/55000),(427923/500000)), ((18199/62500),(698167/1000000)), ((24933/200000),(464689/1000000)), ((58417/200000),(7818/15625)), ((629041/1000000),(13226/15625)), ((664747/1000000),1), ((124633/1000000),(62437/125000)), ((127/1000),(77787/200000)), ((744377/1000000),1)]
def cutGroup4 : List Cut := [⟨25,13,true,(744377/1000000)⟩, ⟨1,4,true,(234277/500000)⟩, ⟨2,2,false,(436497/500000)⟩, ⟨2,10,true,(664747/1000000)⟩, ⟨4,11,false,(62437/125000)⟩, ⟨5,5,false,(427923/500000)⟩, ⟨26,7,true,(24933/200000)⟩, ⟨6,9,true,(629041/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124601/1000000),(71747/125000)), ((127/1000),(51951/100000)), ((480679/1000000),(436497/500000)), ((53253/125000),(427923/500000)), ((234277/500000),(873189/1000000)), ((53253/125000),(427923/500000)), ((294679/1000000),(693413/1000000)), ((24933/200000),(459029/1000000)), ((14779/50000),(7818/15625)), ((629041/1000000),(840579/1000000)), ((664747/1000000),1), ((124633/1000000),(62437/125000)), ((127/1000),(190629/500000)), ((744377/1000000),1)]
def cutGroup5 : List Cut := [⟨7,9,false,(840579/1000000)⟩, ⟨8,6,false,(693413/1000000)⟩, ⟨10,6,true,(294679/1000000)⟩, ⟨11,8,true,(14779/50000)⟩, ⟨12,7,false,(459029/1000000)⟩, ⟨13,12,false,(190629/500000)⟩, ⟨14,3,false,(427923/500000)⟩, ⟨14,5,true,(53253/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24933/200000),(71747/125000)), ((127191/1000000),(51951/100000)), ((480679/1000000),(872809/1000000)), ((42621/100000),(427923/500000)), ((234277/500000),(872809/1000000)), ((53253/125000),(427923/500000)), ((294679/1000000),(693413/1000000)), ((24933/200000),(459029/1000000)), ((14779/50000),(7818/15625)), ((629041/1000000),(840579/1000000)), ((664747/1000000),1), ((24933/200000),(62437/125000)), ((127191/1000000),(190629/500000)), ((744377/1000000),1)]
def cutGroup6 : List Cut := [⟨27,4,false,(436497/500000)⟩, ⟨28,0,true,(24933/200000)⟩, ⟨29,11,true,(24933/200000)⟩, ⟨15,2,false,(872809/1000000)⟩, ⟨16,4,false,(872809/1000000)⟩, ⟨17,12,true,(127191/1000000)⟩, ⟨18,1,true,(127191/1000000)⟩, ⟨19,3,true,(42621/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨20,0,false,(57379/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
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
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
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
  exact coordinate_bounds p hbox hs hstate92


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-196158843629/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1341816933/15625000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6892145317/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-58687757017/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((22443366713/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-229664296963/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13514349513/100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-93748359787/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-34450573729/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((46167767593/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3443381923/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨145, false, (143472212239/250000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨138, false, (13691120767/20000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨124, false, (427923/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (372809/500000)⟩, ⟨58, false, (175067/200000)⟩, ⟨49, false, (167396237981/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨34, false, (102496376913/125000000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (18933458689/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨134, true, (213056703147/500000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (213023828763/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (25250142129/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (685178477023/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((685178477023/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (837004847431/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((837004847431/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (686509418391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((686509418391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (286976171237/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((286976171237/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143472212239/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143472212239/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (349502408533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((349502408533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (82924559597/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((82924559597/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (13691120767/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((13691120767/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (574989295443/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((574989295443/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25682884089/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25682884089/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (872809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((872809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (373161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((373161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (14394104061/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((14394104061/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (214263714249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((214263714249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (872809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((872809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (427923/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((427923/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (372809/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((372809/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (175067/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((175067/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (167396237981/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((167396237981/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (269039217187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((269039217187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102496376913/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102496376913/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (282170235923/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((282170235923/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (21715043211/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((21715043211/50000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,6) true (18933458689/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-18933458689/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (238753251801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-238753251801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (213056703147/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-213056703147/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127191/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127191/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (213023828763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-213023828763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (25250142129/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-25250142129/250000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,0,2,7,8⟩
def clause : Clause := [[(-1,[12, 178]), (-1,[17, 128]), (1,[18, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(-1,[257, 178]), (1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 6 0 2 1 7
def clause : Clause := [[(-1,[12, 367]), (1,[127, 36]), (-1,[17, 236]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(1,[134, 678]), (-1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    signed_clause hs C99.terms (by simpa [C99.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 81, 64], ⟨25, true, (287/1000)⟩⟩, ⟨.polynomial 1, [70, 66, 45], ⟨245, true, (280667/1000000)⟩⟩, ⟨.polynomial 2, [58, 48, 39], ⟨349, true, (424753/1000000)⟩⟩, ⟨.polynomial 3, [98, 86, 96, 92, 30], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [98, 66, 97, 70, 20], ⟨29, true, (10573/100000)⟩⟩, ⟨.polynomial 5, [95, 71, 0, 72, 33], ⟨289, true, (294867/1000000)⟩⟩, ⟨.polynomial 6, [78, 72, 77, 73, 17], ⟨234, true, (4147/40000)⟩⟩, ⟨.polynomial 7, [76, 70, 73, 72, 24], ⟨269, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (131143/1000000)⟩, ⟨234, true, (4147/40000)⟩, ⟨289, true, (294867/1000000)⟩, ⟨29, true, (10573/100000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (424753/1000000)⟩, ⟨245, true, (280667/1000000)⟩, ⟨25, true, (287/1000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [97, 63, 94, 66, 32], ⟨358, true, (12199/100000)⟩⟩, ⟨.polynomial 9, [96, 64, 95, 65, 33], ⟨378, true, (112881/1000000)⟩⟩, ⟨.polynomial 10, [96, 7, 95, 65, 34], ⟨389, true, (22021/125000)⟩⟩, ⟨.polynomial 11, [68, 58, 8, 63, 17], ⟨346, true, (1491/12500)⟩⟩, ⟨.polynomial 12, [66, 59, 65, 64, 18], ⟨356, true, (68201/500000)⟩⟩, ⟨.polynomial 13, [6, 49, 79, 68, 23], ⟨248, true, (113727/1000000)⟩⟩, ⟨.polynomial 14, [103, 78, 95, 88, 41], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [104, 49, 98, 68, 24], ⟨59, true, (4147/40000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (4147/40000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (113727/1000000)⟩, ⟨356, true, (68201/500000)⟩, ⟨346, true, (1491/12500)⟩, ⟨389, true, (22021/125000)⟩, ⟨378, true, (112881/1000000)⟩, ⟨358, true, (12199/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [109, 55, 93, 86, 29], ⟨14, true, (142353/1000000)⟩⟩, ⟨.polynomial 17, [13, 51, 94, 71, 23], ⟨15, true, (701/6250)⟩⟩, ⟨.polynomial 18, [86, 47, 77, 55, 30], ⟨478, true, (27813/200000)⟩⟩, ⟨.polynomial 19, [14, 58, 96, 85, 39], ⟨129, true, (28089/250000)⟩⟩, ⟨.polynomial 20, [86, 49, 14, 57, 22], ⟨279, true, (133959/1000000)⟩⟩, ⟨.polynomial 21, [11, 5, 50, 110, 10, 102, 40], ⟨379, true, (5291/50000)⟩⟩, ⟨.polynomial 22, [61, 114, 2, 106, 88, 102, 38], ⟨69, true, (117939/1000000)⟩⟩, ⟨.polynomial 23, [9, 0, 59, 115, 89, 98, 34], ⟨46, true, (119043/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (119043/1000000)⟩, ⟨69, true, (117939/1000000)⟩, ⟨379, true, (5291/50000)⟩, ⟨279, true, (133959/1000000)⟩, ⟨129, true, (28089/250000)⟩, ⟨478, true, (27813/200000)⟩, ⟨15, true, (701/6250)⟩, ⟨14, true, (142353/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 15, 99, 78, 102, 11, 47], ⟨168, true, (101479/1000000)⟩⟩, ⟨.polynomial 25, [23, 72, 90, 22, 94, 78, 43], ⟨456, true, (24557/200000)⟩⟩, ⟨.polynomial 26, [95, 4, 87, 23, 94, 73, 44], ⟨467, true, (100977/1000000)⟩⟩, ⟨.polynomial 27, [26, 67, 91, 10, 108, 97, 31], ⟨27, true, (138619/1000000)⟩⟩, ⟨.polynomial 28, [117, 68, 10, 84, 24, 71, 37], ⟨47, true, (11593/100000)⟩⟩, ⟨.polynomial 29, [118, 68, 11, 26, 25, 70, 38], ⟨49, true, (287727/1000000)⟩⟩, ⟨.polynomial 30, [20, 64, 59, 84, 19, 65, 31], ⟨379, true, (109227/1000000)⟩⟩, ⟨.polynomial 31, [18, 108, 113, 80, 119, 65, 54], ⟨169, true, (113627/1000000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (113627/1000000)⟩, ⟨379, true, (109227/1000000)⟩, ⟨49, true, (287727/1000000)⟩, ⟨47, true, (11593/100000)⟩, ⟨27, true, (138619/1000000)⟩, ⟨467, true, (100977/1000000)⟩, ⟨456, true, (24557/200000)⟩, ⟨168, true, (101479/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 107, 2, 92, 27, 70, 60], ⟨689, true, (14657/100000)⟩⟩, ⟨.polynomial 33, [103, 62, 72, 92, 13, 14, 48], ⟨178, true, (76241/500000)⟩⟩, ⟨.polynomial 34, [123, 64, 16, 3, 30, 65, 43], ⟨79, true, (19857/200000)⟩⟩, ⟨.polynomial 35, [92, 64, 85, 72, 90, 65, 40], ⟨148, true, (53093/250000)⟩⟩, ⟨.polynomial 36, [90, 65, 86, 67, 27, 66, 37], ⟨379, true, (1901/15625)⟩⟩, ⟨.polynomial 37, [129, 13, 106], ⟨24, true, (305043/1000000)⟩⟩, ⟨.polynomial 38, [10, 119, 102], ⟨25, true, (324619/1000000)⟩⟩, ⟨.polynomial 39, [10, 120, 82], ⟨45, true, (30193/100000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (30193/100000)⟩, ⟨25, true, (324619/1000000)⟩, ⟨24, true, (305043/1000000)⟩, ⟨379, true, (1901/15625)⟩, ⟨148, true, (53093/250000)⟩, ⟨79, true, (19857/200000)⟩, ⟨178, true, (76241/500000)⟩, ⟨689, true, (14657/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (30193/100000)⟩, ⟨25, true, (324619/1000000)⟩, ⟨24, true, (305043/1000000)⟩, ⟨379, true, (1901/15625)⟩, ⟨148, true, (53093/250000)⟩, ⟨79, true, (19857/200000)⟩, ⟨178, true, (76241/500000)⟩, ⟨689, true, (14657/100000)⟩, ⟨169, true, (113627/1000000)⟩, ⟨47, true, (11593/100000)⟩, ⟨27, true, (138619/1000000)⟩, ⟨467, true, (100977/1000000)⟩, ⟨456, true, (24557/200000)⟩, ⟨168, true, (101479/1000000)⟩, ⟨46, true, (119043/1000000)⟩, ⟨279, true, (133959/1000000)⟩, ⟨129, true, (28089/250000)⟩, ⟨478, true, (27813/200000)⟩, ⟨15, true, (701/6250)⟩, ⟨14, true, (142353/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (113727/1000000)⟩, ⟨356, true, (68201/500000)⟩, ⟨346, true, (1491/12500)⟩, ⟨358, true, (12199/100000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨138, false, (13691120767/20000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨124, false, (427923/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (372809/500000)⟩, ⟨58, false, (175067/200000)⟩, ⟨49, false, (167396237981/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨34, false, (102496376913/125000000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨134, true, (213056703147/500000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (213023828763/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 85, 87, 88, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 109, 110, 112, 113, 115, 116, 117, 119, 121, 122, 126, 128, 129, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [9, 5, 60], ⟨49, true, (61643/200000)⟩⟩, ⟨.polynomial 41, [86, 81, 23], ⟨235, true, (161201/500000)⟩⟩, ⟨.polynomial 42, [84, 82, 14], ⟨245, true, (61757/200000)⟩⟩, ⟨.polynomial 43, [85, 81, 14], ⟨247, true, (286977/1000000)⟩⟩, ⟨.polynomial 44, [83, 19, 59], ⟨259, true, (319959/1000000)⟩⟩, ⟨.polynomial 45, [25, 8, 60], ⟨359, true, (345807/1000000)⟩⟩, ⟨.polynomial 46, [76, 74, 19], ⟨138, true, (287479/1000000)⟩⟩, ⟨.polynomial 47, [77, 74, 15], ⟨139, true, (299627/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (299627/1000000)⟩, ⟨138, true, (287479/1000000)⟩, ⟨359, true, (345807/1000000)⟩, ⟨259, true, (319959/1000000)⟩, ⟨247, true, (286977/1000000)⟩, ⟨245, true, (61757/200000)⟩, ⟨235, true, (161201/500000)⟩, ⟨49, true, (61643/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [25, 68, 62], ⟨489, true, (65013/200000)⟩⟩, ⟨.polynomial 49, [27], ⟨13, true, (701/6250)⟩⟩, ⟨.polynomial 50, [76], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 50, [85], ⟨145, false, (573887/1000000)⟩⟩, ⟨.polynomial 51, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [66, 95, 27, 108, 65, 59], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 96, 28, 109, 106, 98, 86], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [67, 94, 105, 25, 68, 57], ⟨247, false, (597/1000)⟩⟩]
def state6 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (573887/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (701/6250)⟩, ⟨489, true, (65013/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 95, 106, 26, 110, 14], ⟨357, true, (136993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 94, 103, 112, 17, 14, 81], ⟨456, true, (16299/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 95, 104, 113, 27, 14, 35], ⟨467, true, (14793/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [69, 96, 105, 114, 18, 100, 10], ⟨469, true, (187283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 42, 111, 113, 108, 12, 78], ⟨169, true, (159049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 6, 107, 114, 40, 95, 25], ⟨146, true, (203499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 108, 115, 111, 91, 28], ⟨167, true, (33857/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 88, 113, 32, 111, 84, 81], ⟨179, true, (118069/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨167, true, (33857/250000)⟩, ⟨146, true, (203499/1000000)⟩, ⟨169, true, (159049/1000000)⟩, ⟨469, true, (187283/500000)⟩, ⟨467, true, (14793/100000)⟩, ⟨456, true, (16299/100000)⟩, ⟨357, true, (136993/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [10, 81, 111, 114, 116, 48, 9], ⟨378, true, (143749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [68, 92, 50, 110, 101, 0, 79], ⟨678, true, (1001/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 8, 106, 108, 122, 45, 44], ⟨16, true, (51117/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 9, 107, 109, 108, 22], ⟨269, true, (17083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 6, 98, 51, 125, 30, 124], ⟨26, true, (2407/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 7, 99, 52, 16, 17], ⟨456, false, (424253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 90, 33, 103, 20, 49, 118], ⟨17, true, (51237/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 90, 100, 14, 128, 32, 127], ⟨27, true, (83519/500000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (83519/500000)⟩, ⟨17, true, (51237/500000)⟩, ⟨456, false, (424253/1000000)⟩, ⟨26, true, (2407/20000)⟩, ⟨269, true, (17083/125000)⟩, ⟨16, true, (51117/500000)⟩, ⟨678, true, (1001/8000)⟩, ⟨378, true, (143749/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (83519/500000)⟩, ⟨17, true, (51237/500000)⟩, ⟨456, false, (424253/1000000)⟩, ⟨26, true, (2407/20000)⟩, ⟨269, true, (17083/125000)⟩, ⟨16, true, (51117/500000)⟩, ⟨678, true, (1001/8000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (33857/250000)⟩, ⟨146, true, (203499/1000000)⟩, ⟨169, true, (159049/1000000)⟩, ⟨469, true, (187283/500000)⟩, ⟨467, true, (14793/100000)⟩, ⟨456, true, (16299/100000)⟩, ⟨357, true, (136993/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (573887/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (701/6250)⟩, ⟨489, true, (65013/200000)⟩, ⟨139, true, (299627/1000000)⟩, ⟨138, true, (287479/1000000)⟩, ⟨359, true, (345807/1000000)⟩, ⟨45, true, (30193/100000)⟩, ⟨379, true, (1901/15625)⟩, ⟨148, true, (53093/250000)⟩, ⟨689, true, (14657/100000)⟩, ⟨47, true, (11593/100000)⟩, ⟨168, true, (101479/1000000)⟩, ⟨46, true, (119043/1000000)⟩, ⟨129, true, (28089/250000)⟩, ⟨248, true, (113727/1000000)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨138, false, (13691120767/20000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨124, false, (427923/500000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (175067/200000)⟩, ⟨49, false, (167396237981/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨34, false, (102496376913/125000000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨134, true, (213056703147/500000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (213023828763/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 32, 35, 36, 39, 41, 45, 46, 48, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 125, 126, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [40, 30, 16, 74, 26, 7, 61], ⟨679, true, (25393/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 11, 74, 75, 76, 25], ⟨356, true, (18221/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [41, 12, 75, 76, 78, 29, 23], ⟨468, true, (142267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 69, 71, 74, 34, 95, 8], ⟨67, true, (133603/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [38, 65, 66, 67, 79, 27, 26], ⟨137, true, (68861/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [39, 66, 67, 68, 3, 21, 78], ⟨367, true, (25891/250000)⟩⟩, ⟨.polynomial 52, [100, 60], ⟨58, true, (404633/1000000)⟩⟩, ⟨.polynomial 53, [10, 38, 92], ⟨24, true, (332393/1000000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (332393/1000000)⟩, ⟨58, true, (404633/1000000)⟩, ⟨367, true, (25891/250000)⟩, ⟨137, true, (68861/200000)⟩, ⟨67, true, (133603/1000000)⟩, ⟨468, true, (142267/1000000)⟩, ⟨356, true, (18221/125000)⟩, ⟨679, true, (25393/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [8, 99, 90], ⟨25, true, (176519/500000)⟩⟩, ⟨.polynomial 54, [102, 98, 25], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [101, 6, 74], ⟨56, true, (319603/1000000)⟩⟩, ⟨.polynomial 56, [99, 94, 9], ⟨235, true, (41471/125000)⟩⟩, ⟨.polynomial 57, [100, 16, 85], ⟨239, true, (40333/125000)⟩⟩, ⟨.polynomial 1, [98, 96, 26], ⟨245, true, (34899/100000)⟩⟩, ⟨.polynomial 58, [99, 95, 26], ⟨247, true, (33393/100000)⟩⟩, ⟨.polynomial 59, [96, 95, 21], ⟨278, true, (2489/8000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (2489/8000)⟩, ⟨247, true, (33393/100000)⟩, ⟨245, true, (34899/100000)⟩, ⟨239, true, (40333/125000)⟩, ⟨235, true, (41471/125000)⟩, ⟨56, true, (319603/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (176519/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [96, 20, 44], ⟨289, true, (188117/500000)⟩⟩, ⟨.polynomial 61, [31, 43, 79], ⟨359, true, (351657/1000000)⟩⟩, ⟨.polynomial 62, [92, 34, 48], ⟨138, true, (78137/250000)⟩⟩, ⟨.polynomial 63, [93, 92, 29], ⟨139, true, (345049/1000000)⟩⟩, ⟨.polynomial 64, [88, 87, 27], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 65, [87, 85, 29], ⟨156, true, (80357/250000)⟩⟩, ⟨.polynomial 66, [86, 84, 21], ⟨569, true, (71893/250000)⟩⟩, ⟨.polynomial 4, [15, 55, 118, 107, 72], ⟨29, true, (119049/1000000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (119049/1000000)⟩, ⟨569, true, (71893/250000)⟩, ⟨156, true, (80357/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (345049/1000000)⟩, ⟨138, true, (78137/250000)⟩, ⟨359, true, (351657/1000000)⟩, ⟨289, true, (188117/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [111, 108, 11, 57, 68], ⟨234, true, (11599/100000)⟩⟩, ⟨.polynomial 67, [104, 6, 101, 100, 44], ⟨358, true, (144653/1000000)⟩⟩, ⟨.polynomial 68, [101, 20, 40, 100, 67], ⟨356, true, (147157/1000000)⟩⟩, ⟨.polynomial 69, [2, 97, 13, 103, 44], ⟨248, true, (141317/1000000)⟩⟩, ⟨.polynomial 70, [106, 98, 104, 100, 45], ⟨148, true, (214299/1000000)⟩⟩, ⟨.polynomial 14, [123, 111, 120, 17, 88], ⟨357, true, (27651/200000)⟩⟩, ⟨.polynomial 16, [125, 9, 120, 116, 76], ⟨14, true, (73707/500000)⟩⟩, ⟨.polynomial 17, [51, 96, 121, 106, 70], ⟨15, true, (113013/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (113013/1000000)⟩, ⟨14, true, (73707/500000)⟩, ⟨357, true, (27651/200000)⟩, ⟨148, true, (214299/1000000)⟩, ⟨248, true, (141317/1000000)⟩, ⟨356, true, (147157/1000000)⟩, ⟨358, true, (144653/1000000)⟩, ⟨234, true, (11599/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [117, 9, 115, 43, 34], ⟨269, true, (72573/500000)⟩⟩, ⟨.polynomial 72, [62, 115, 124, 18, 91], ⟨457, true, (96331/1000000)⟩⟩, ⟨.polynomial 18, [19, 95, 18, 101, 79], ⟨478, true, (80381/500000)⟩⟩, ⟨.polynomial 19, [11, 14, 125, 119, 87], ⟨129, true, (60181/500000)⟩⟩, ⟨.polynomial 20, [120, 97, 19, 103, 72], ⟨279, true, (72491/500000)⟩⟩, ⟨.polynomial 22, [16, 40, 1, 68, 121, 42, 86], ⟨69, true, (142401/1000000)⟩⟩, ⟨.polynomial 23, [10, 0, 59, 41, 122, 127, 82], ⟨46, true, (70913/500000)⟩⟩, ⟨.polynomial 73, [104, 132, 19, 28, 21, 44, 81], ⟨69, true, (22181/125000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (22181/125000)⟩, ⟨46, true, (70913/500000)⟩, ⟨69, true, (142401/1000000)⟩, ⟨279, true, (72491/500000)⟩, ⟨129, true, (60181/500000)⟩, ⟨478, true, (80381/500000)⟩, ⟨457, true, (96331/1000000)⟩, ⟨269, true, (72573/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨69, true, (22181/125000)⟩, ⟨46, true, (70913/500000)⟩, ⟨279, true, (72491/500000)⟩, ⟨478, true, (80381/500000)⟩, ⟨457, true, (96331/1000000)⟩, ⟨269, true, (72573/500000)⟩, ⟨15, true, (113013/1000000)⟩, ⟨14, true, (73707/500000)⟩, ⟨357, true, (27651/200000)⟩, ⟨148, true, (214299/1000000)⟩, ⟨248, true, (141317/1000000)⟩, ⟨356, true, (147157/1000000)⟩, ⟨358, true, (144653/1000000)⟩, ⟨156, true, (80357/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (345049/1000000)⟩, ⟨138, true, (78137/250000)⟩, ⟨247, true, (33393/100000)⟩, ⟨245, true, (34899/100000)⟩, ⟨56, true, (319603/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (176519/500000)⟩, ⟨58, true, (404633/1000000)⟩, ⟨137, true, (68861/200000)⟩, ⟨468, true, (142267/1000000)⟩, ⟨27, true, (83519/500000)⟩, ⟨17, true, (51237/500000)⟩, ⟨26, true, (2407/20000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨146, true, (203499/1000000)⟩, ⟨169, true, (159049/1000000)⟩, ⟨469, true, (187283/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (701/6250)⟩, ⟨489, true, (65013/200000)⟩, ⟨45, true, (30193/100000)⟩, ⟨379, true, (1901/15625)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (175067/200000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨34, false, (102496376913/125000000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨134, true, (213056703147/500000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (213023828763/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 25, 26, 29, 30, 31, 33, 35, 37, 40, 41, 43, 47, 49, 50, 51, 55, 56, 57, 59, 60, 61, 65, 66, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [72, 88, 12, 85, 77, 83, 34], ⟨268, true, (25123/250000)⟩⟩, ⟨.polynomial 75, [11, 75, 38, 89, 85, 34, 50], ⟨346, true, (71787/500000)⟩⟩, ⟨.polynomial 28, [95, 72, 8, 80, 38, 6, 49], ⟨47, true, (2931/25000)⟩⟩, ⟨.polynomial 76, [75, 26, 15, 73, 80, 71, 37], ⟨178, true, (176869/1000000)⟩⟩, ⟨.polynomial 77, [84, 93, 42, 37, 97, 28, 63], ⟨568, true, (178311/1000000)⟩⟩, ⟨.polynomial 78, [81, 94, 11, 38, 41, 0, 63], ⟨168, true, (112149/1000000)⟩⟩, ⟨.polynomial 79, [86, 0, 79, 39, 82, 30, 41], ⟨568, true, (202411/1000000)⟩⟩, ⟨.polynomial 80, [16, 81, 23, 38, 84, 37, 42], ⟨689, true, (6579/31250)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (6579/31250)⟩, ⟨568, true, (202411/1000000)⟩, ⟨168, true, (112149/1000000)⟩, ⟨568, true, (178311/1000000)⟩, ⟨178, true, (176869/1000000)⟩, ⟨47, true, (2931/25000)⟩, ⟨346, true, (71787/500000)⟩, ⟨268, true, (25123/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [101, 36, 14, 47, 44, 73, 55], ⟨79, true, (7599/62500)⟩⟩, ⟨.polynomial 35, [88, 73, 25, 78, 86, 37, 53], ⟨148, true, (227969/1000000)⟩⟩, ⟨.polynomial 36, [86, 74, 26, 75, 22, 38, 51], ⟨379, true, (66121/500000)⟩⟩, ⟨.polynomial 37, [38, 12, 96], ⟨24, true, (44397/125000)⟩⟩, ⟨.polynomial 81, [104, 12, 86], ⟨39, true, (45431/125000)⟩⟩, ⟨.polynomial 39, [10, 104, 17], ⟨45, true, (306571/1000000)⟩⟩, ⟨.polynomial 40, [11, 5, 83], ⟨49, true, (20739/62500)⟩⟩, ⟨.polynomial 41, [103, 98, 26], ⟨235, true, (333157/1000000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (333157/1000000)⟩, ⟨49, true, (20739/62500)⟩, ⟨45, true, (306571/1000000)⟩, ⟨39, true, (45431/125000)⟩, ⟨24, true, (44397/125000)⟩, ⟨379, true, (66121/500000)⟩, ⟨148, true, (227969/1000000)⟩, ⟨79, true, (7599/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [104, 21, 90], ⟨239, true, (165573/500000)⟩⟩, ⟨.polynomial 83, [100, 16, 10], ⟨258, true, (395903/1000000)⟩⟩, ⟨.polynomial 84, [17, 23, 10], ⟨289, true, (228083/500000)⟩⟩, ⟨.polynomial 85, [17, 94, 48], ⟨134, true, (440073/1000000)⟩⟩, ⟨.polynomial 86, [98, 9, 89], ⟨349, true, (92799/200000)⟩⟩, ⟨.polynomial 45, [29, 10, 86], ⟨359, true, (363497/1000000)⟩⟩, ⟨.polynomial 46, [97, 55, 16], ⟨138, true, (161609/500000)⟩⟩, ⟨.polynomial 87, [27, 93, 91], ⟨145, true, (282331/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (282331/1000000)⟩, ⟨138, true, (161609/500000)⟩, ⟨359, true, (363497/1000000)⟩, ⟨349, true, (92799/200000)⟩, ⟨134, true, (440073/1000000)⟩, ⟨289, true, (228083/500000)⟩, ⟨258, true, (395903/1000000)⟩, ⟨239, true, (165573/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [27, 93, 88], ⟨489, true, (173381/500000)⟩⟩, ⟨.polynomial 49, [31], ⟨13, true, (113013/1000000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (717669/1000000)⟩⟩, ⟨.polynomial 50, [7], ⟨145, false, (559927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 113, 29, 55, 48, 115, 105], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 111, 120, 54, 122, 13], ⟨357, true, (69221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [92, 112, 121, 55, 52, 12], ⟨578, true, (53949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [91, 30, 120, 58, 17, 49, 103], ⟨456, true, (5413/31250)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (5413/31250)⟩, ⟨578, true, (53949/500000)⟩, ⟨357, true, (69221/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨145, false, (559927/1000000)⟩, ⟨134, false, (717669/1000000)⟩, ⟨13, true, (113013/1000000)⟩, ⟨489, true, (173381/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 31, 121, 59, 29, 49, 35], ⟨467, true, (16223/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 32, 122, 60, 18, 117, 8], ⟨469, true, (197347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [94, 33, 123, 61, 25, 36, 98], ⟨679, true, (3333/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 46, 54, 127, 125, 50, 102], ⟨169, true, (92647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [93, 7, 125, 128, 43, 16, 26], ⟨146, true, (211919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [94, 8, 126, 129, 63, 60, 33], ⟨167, true, (157129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [94, 42, 129, 35, 128, 52, 105], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [93, 7, 122, 124, 133, 46, 45], ⟨16, true, (103031/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (103031/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (157129/1000000)⟩, ⟨146, true, (211919/1000000)⟩, ⟨169, true, (92647/500000)⟩, ⟨679, true, (3333/31250)⟩, ⟨469, true, (197347/500000)⟩, ⟨467, true, (16223/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨16, true, (103031/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (157129/1000000)⟩, ⟨146, true, (211919/1000000)⟩, ⟨169, true, (92647/500000)⟩, ⟨679, true, (3333/31250)⟩, ⟨469, true, (197347/500000)⟩, ⟨467, true, (16223/100000)⟩, ⟨456, true, (5413/31250)⟩, ⟨578, true, (53949/500000)⟩, ⟨357, true, (69221/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨145, false, (559927/1000000)⟩, ⟨134, false, (717669/1000000)⟩, ⟨13, true, (113013/1000000)⟩, ⟨489, true, (173381/500000)⟩, ⟨145, true, (282331/1000000)⟩, ⟨138, true, (161609/500000)⟩, ⟨359, true, (363497/1000000)⟩, ⟨349, true, (92799/200000)⟩, ⟨289, true, (228083/500000)⟩, ⟨258, true, (395903/1000000)⟩, ⟨239, true, (165573/500000)⟩, ⟨39, true, (45431/125000)⟩, ⟨24, true, (44397/125000)⟩, ⟨379, true, (66121/500000)⟩, ⟨148, true, (227969/1000000)⟩, ⟨689, true, (6579/31250)⟩, ⟨568, true, (202411/1000000)⟩, ⟨168, true, (112149/1000000)⟩, ⟨47, true, (2931/25000)⟩, ⟨346, true, (71787/500000)⟩, ⟨268, true, (25123/250000)⟩, ⟨69, true, (22181/125000)⟩, ⟨46, true, (70913/500000)⟩, ⟨478, true, (80381/500000)⟩, ⟨457, true, (96331/1000000)⟩, ⟨14, true, (73707/500000)⟩, ⟨248, true, (141317/1000000)⟩, ⟨356, true, (147157/1000000)⟩, ⟨156, true, (80357/250000)⟩, ⟨139, true, (345049/1000000)⟩, ⟨56, true, (319603/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (176519/500000)⟩, ⟨137, true, (68861/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (213023828763/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 43, 44, 47, 50, 51, 53, 55, 59, 60, 61, 63, 72, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 3, 78, 31, 96, 24, 95], ⟨26, true, (63487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 74, 26, 82, 15, 38, 93], ⟨17, true, (5201/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [57, 42, 80, 41, 49, 14], ⟨456, false, (406753/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 75, 48, 13, 99, 47, 98], ⟨27, true, (195579/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 8, 81, 82, 83, 22], ⟨356, true, (18531/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 9, 82, 83, 85, 31, 20], ⟨468, true, (29499/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 78, 80, 42, 40, 48, 6], ⟨67, true, (29089/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 8, 80, 81, 1, 36, 34], ⟨678, true, (8473/62500)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (8473/62500)⟩, ⟨67, true, (29089/200000)⟩, ⟨468, true, (29499/200000)⟩, ⟨356, true, (18531/125000)⟩, ⟨27, true, (195579/1000000)⟩, ⟨456, false, (406753/1000000)⟩, ⟨17, true, (5201/50000)⟩, ⟨26, true, (63487/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [58, 76, 81, 43, 94, 28], ⟨279, true, (15581/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 77, 78, 18, 103, 52, 32], ⟨37, true, (73269/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 78, 79, 19, 89, 27, 51], ⟨137, true, (188491/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 79, 80, 20, 6, 22, 88], ⟨367, true, (2609/25000)⟩⟩, ⟨.polynomial 0, [8, 105, 96], ⟨25, true, (381579/1000000)⟩⟩, ⟨.polynomial 55, [106, 6, 83], ⟨56, true, (66289/200000)⟩⟩, ⟨.polynomial 88, [104, 97, 2], ⟨237, true, (7259/25000)⟩⟩, ⟨.polynomial 1, [102, 100, 23], ⟨245, true, (22451/62500)⟩⟩]
def state20 : List Endpoint := [⟨245, true, (22451/62500)⟩, ⟨237, true, (7259/25000)⟩, ⟨56, true, (66289/200000)⟩, ⟨25, true, (381579/1000000)⟩, ⟨367, true, (2609/25000)⟩, ⟨137, true, (188491/500000)⟩, ⟨37, true, (73269/200000)⟩, ⟨279, true, (15581/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [103, 99, 23], ⟨247, true, (34823/100000)⟩⟩, ⟨.polynomial 59, [100, 49, 9], ⟨278, true, (16453/50000)⟩⟩, ⟨.polynomial 89, [49, 96, 21], ⟨134, true, (448493/1000000)⟩⟩, ⟨.polynomial 61, [29, 44, 88], ⟨359, true, (90921/250000)⟩⟩, ⟨.polynomial 62, [98, 31, 49], ⟨138, true, (326597/1000000)⟩⟩, ⟨.polynomial 63, [99, 98, 25], ⟨139, true, (185647/500000)⟩⟩, ⟨.polynomial 64, [96, 95, 23], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 65, [95, 93, 25], ⟨156, true, (343129/1000000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (343129/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (185647/500000)⟩, ⟨138, true, (326597/1000000)⟩, ⟨359, true, (90921/250000)⟩, ⟨134, true, (448493/1000000)⟩, ⟨278, true, (16453/50000)⟩, ⟨247, true, (34823/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [94, 93, 29], ⟨569, true, (18291/62500)⟩⟩, ⟨.polynomial 6, [114, 111, 47, 63, 82], ⟨234, true, (127563/1000000)⟩⟩, ⟨.polynomial 90, [120, 104, 40, 21, 81], ⟨36, true, (46571/500000)⟩⟩, ⟨.polynomial 67, [109, 6, 107, 106, 40], ⟨358, true, (73907/500000)⟩⟩, ⟨.polynomial 91, [108, 6, 47, 7, 41], ⟨389, true, (259269/1000000)⟩⟩, ⟨.polynomial 68, [108, 17, 39, 107, 83], ⟨356, true, (2318/15625)⟩⟩, ⟨.polynomial 69, [4, 106, 14, 110, 77], ⟨248, true, (73971/500000)⟩⟩, ⟨.polynomial 16, [126, 8, 123, 119, 90], ⟨14, true, (2314/15625)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (2314/15625)⟩, ⟨248, true, (73971/500000)⟩, ⟨356, true, (2318/15625)⟩, ⟨389, true, (259269/1000000)⟩, ⟨358, true, (73907/500000)⟩, ⟨36, true, (46571/500000)⟩, ⟨234, true, (127563/1000000)⟩, ⟨569, true, (18291/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (2314/15625)⟩, ⟨248, true, (73971/500000)⟩, ⟨356, true, (2318/15625)⟩, ⟨389, true, (259269/1000000)⟩, ⟨358, true, (73907/500000)⟩, ⟨36, true, (46571/500000)⟩, ⟨234, true, (127563/1000000)⟩, ⟨569, true, (18291/62500)⟩, ⟨156, true, (343129/1000000)⟩, ⟨139, true, (185647/500000)⟩, ⟨138, true, (326597/1000000)⟩, ⟨359, true, (90921/250000)⟩, ⟨134, true, (448493/1000000)⟩, ⟨278, true, (16453/50000)⟩, ⟨247, true, (34823/100000)⟩, ⟨245, true, (22451/62500)⟩, ⟨237, true, (7259/25000)⟩, ⟨56, true, (66289/200000)⟩, ⟨25, true, (381579/1000000)⟩, ⟨137, true, (188491/500000)⟩, ⟨37, true, (73269/200000)⟩, ⟨279, true, (15581/100000)⟩, ⟨468, true, (29499/200000)⟩, ⟨27, true, (195579/1000000)⟩, ⟨456, false, (406753/1000000)⟩, ⟨17, true, (5201/50000)⟩, ⟨26, true, (63487/500000)⟩, ⟨16, true, (103031/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨146, true, (211919/1000000)⟩, ⟨169, true, (92647/500000)⟩, ⟨469, true, (197347/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨134, false, (717669/1000000)⟩, ⟨13, true, (113013/1000000)⟩, ⟨489, true, (173381/500000)⟩, ⟨145, true, (282331/1000000)⟩, ⟨258, true, (395903/1000000)⟩, ⟨379, true, (66121/500000)⟩, ⟨148, true, (227969/1000000)⟩, ⟨568, true, (202411/1000000)⟩, ⟨47, true, (2931/25000)⟩, ⟨69, true, (22181/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨379, false, (349502408533/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 35, 36, 38, 43, 45, 46, 47, 48, 53, 57, 58, 60, 62, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [34, 68, 88, 76, 50], ⟨15, true, (113133/1000000)⟩⟩, ⟨.polynomial 92, [85, 9, 83, 30, 25], ⟨126, true, (63453/500000)⟩⟩, ⟨.polynomial 71, [86, 9, 84, 33, 26], ⟨269, true, (31431/200000)⟩⟩, ⟨.polynomial 72, [44, 84, 92, 17, 66], ⟨457, true, (49837/500000)⟩⟩, ⟨.polynomial 93, [27, 75, 29, 18, 61], ⟨47, true, (126973/1000000)⟩⟩, ⟨.polynomial 94, [21, 74, 86, 24, 62], ⟨357, true, (36207/250000)⟩⟩, ⟨.polynomial 18, [20, 71, 19, 76, 61], ⟨478, true, (33759/200000)⟩⟩, ⟨.polynomial 23, [8, 49, 42, 33, 90, 94, 61], ⟨46, true, (154471/1000000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (154471/1000000)⟩, ⟨478, true, (33759/200000)⟩, ⟨357, true, (36207/250000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨457, true, (49837/500000)⟩, ⟨269, true, (31431/200000)⟩, ⟨126, true, (63453/500000)⟩, ⟨15, true, (113133/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [76, 13, 17, 25, 19, 35, 60], ⟨69, true, (48463/250000)⟩⟩, ⟨.polynomial 74, [82, 95, 13, 93, 86, 91, 53], ⟨268, true, (101453/1000000)⟩⟩, ⟨.polynomial 75, [11, 84, 45, 96, 93, 42, 64], ⟨346, true, (149279/1000000)⟩⟩, ⟨.polynomial 95, [92, 46, 24, 83, 48, 81, 69], ⟨578, true, (22839/200000)⟩⟩, ⟨.polynomial 96, [89, 40, 47, 31, 15, 83, 65], ⟨178, true, (10107/50000)⟩⟩, ⟨.polynomial 78, [89, 100, 12, 45, 47, 53, 74], ⟨168, true, (57949/500000)⟩⟩, ⟨.polynomial 79, [93, 0, 50, 46, 90, 36, 47], ⟨568, true, (52737/250000)⟩⟩, ⟨.polynomial 80, [54, 89, 25, 46, 92, 45, 48], ⟨689, true, (23317/100000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (23317/100000)⟩, ⟨568, true, (52737/250000)⟩, ⟨168, true, (57949/500000)⟩, ⟨178, true, (10107/50000)⟩, ⟨578, true, (22839/200000)⟩, ⟨346, true, (149279/1000000)⟩, ⟨268, true, (101453/1000000)⟩, ⟨69, true, (48463/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [106, 44, 15, 54, 50, 82, 68], ⟨79, true, (503/4000)⟩⟩, ⟨.polynomial 35, [29, 82, 27, 87, 94, 45, 66], ⟨148, true, (119281/500000)⟩⟩, ⟨.polynomial 36, [94, 83, 28, 84, 22, 46, 64], ⟨379, true, (67423/500000)⟩⟩, ⟨.polynomial 37, [45, 11, 103], ⟨24, true, (74889/200000)⟩⟩, ⟨.polynomial 97, [25, 107, 52], ⟨38, true, (30759/100000)⟩⟩, ⟨.polynomial 81, [26, 12, 95], ⟨39, true, (189997/500000)⟩⟩, ⟨.polynomial 39, [17, 111, 18], ⟨45, true, (319647/1000000)⟩⟩, ⟨.polynomial 40, [18, 6, 93], ⟨49, true, (345723/1000000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (345723/1000000)⟩, ⟨45, true, (319647/1000000)⟩, ⟨39, true, (189997/500000)⟩, ⟨38, true, (30759/100000)⟩, ⟨24, true, (74889/200000)⟩, ⟨379, true, (67423/500000)⟩, ⟨148, true, (119281/500000)⟩, ⟨79, true, (503/4000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [110, 21, 98], ⟨239, true, (68631/200000)⟩⟩, ⟨.polynomial 98, [23, 15, 11], ⟨128, true, (344257/1000000)⟩⟩, ⟨.polynomial 85, [15, 101, 55], ⟨134, true, (227099/500000)⟩⟩, ⟨.polynomial 86, [105, 8, 97], ⟨349, true, (466599/1000000)⟩⟩, ⟨.polynomial 45, [22, 9, 94], ⟨359, true, (186337/500000)⟩⟩, ⟨.polynomial 46, [104, 61, 15], ⟨138, true, (165173/500000)⟩⟩, ⟨.polynomial 87, [26, 101, 99], ⟨145, true, (142837/500000)⟩⟩, ⟨.polynomial 48, [24, 101, 96], ⟨489, true, (70959/200000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (70959/200000)⟩, ⟨145, true, (142837/500000)⟩, ⟨138, true, (165173/500000)⟩, ⟨359, true, (186337/500000)⟩, ⟨349, true, (466599/1000000)⟩, ⟨134, true, (227099/500000)⟩, ⟨128, true, (344257/1000000)⟩, ⟨239, true, (68631/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 99, [38], ⟨123, true, (127563/1000000)⟩⟩, ⟨.polynomial 49, [32], ⟨13, true, (113133/1000000)⟩⟩, ⟨.polynomial 50, [3], ⟨134, false, (357163/500000)⟩⟩, ⟨.polynomial 50, [8], ⟨145, false, (272901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [100, 120, 28, 62, 15, 121, 113], ⟨368, true, (121923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [99, 27, 124, 63, 14, 52, 110], ⟨456, true, (35523/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [100, 28, 125, 64, 33, 52, 31], ⟨467, true, (43211/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [101, 29, 126, 65, 15, 122, 7], ⟨469, true, (202579/500000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (202579/500000)⟩, ⟨467, true, (43211/250000)⟩, ⟨456, true, (35523/200000)⟩, ⟨368, true, (121923/1000000)⟩, ⟨145, false, (272901/500000)⟩, ⟨134, false, (357163/500000)⟩, ⟨13, true, (113133/1000000)⟩, ⟨123, true, (127563/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨469, true, (202579/500000)⟩, ⟨467, true, (43211/250000)⟩, ⟨456, true, (35523/200000)⟩, ⟨368, true, (121923/1000000)⟩, ⟨145, false, (272901/500000)⟩, ⟨134, false, (357163/500000)⟩, ⟨13, true, (113133/1000000)⟩, ⟨123, true, (127563/1000000)⟩, ⟨489, true, (70959/200000)⟩, ⟨145, true, (142837/500000)⟩, ⟨138, true, (165173/500000)⟩, ⟨359, true, (186337/500000)⟩, ⟨349, true, (466599/1000000)⟩, ⟨134, true, (227099/500000)⟩, ⟨128, true, (344257/1000000)⟩, ⟨239, true, (68631/200000)⟩, ⟨45, true, (319647/1000000)⟩, ⟨39, true, (189997/500000)⟩, ⟨38, true, (30759/100000)⟩, ⟨24, true, (74889/200000)⟩, ⟨379, true, (67423/500000)⟩, ⟨148, true, (119281/500000)⟩, ⟨79, true, (503/4000)⟩, ⟨689, true, (23317/100000)⟩, ⟨568, true, (52737/250000)⟩, ⟨168, true, (57949/500000)⟩, ⟨178, true, (10107/50000)⟩, ⟨578, true, (22839/200000)⟩, ⟨346, true, (149279/1000000)⟩, ⟨268, true, (101453/1000000)⟩, ⟨69, true, (48463/250000)⟩, ⟨357, true, (36207/250000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨126, true, (63453/500000)⟩, ⟨14, true, (2314/15625)⟩, ⟨248, true, (73971/500000)⟩, ⟨356, true, (2318/15625)⟩, ⟨36, true, (46571/500000)⟩, ⟨156, true, (343129/1000000)⟩, ⟨139, true, (185647/500000)⟩, ⟨56, true, (66289/200000)⟩, ⟨25, true, (381579/1000000)⟩, ⟨137, true, (188491/500000)⟩, ⟨37, true, (73269/200000)⟩, ⟨279, true, (15581/100000)⟩, ⟨17, true, (5201/50000)⟩, ⟨26, true, (63487/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 38, 40, 41, 42, 45, 48, 49, 57, 58, 59, 60, 61, 65, 66, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 29, 90, 46, 22, 44, 68], ⟨679, true, (54619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 37, 41, 38, 92, 40, 72], ⟨169, true, (4967/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 33, 94, 45, 93, 41, 73], ⟨179, true, (30663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 6, 93, 40, 37, 16, 24], ⟨146, true, (216661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 7, 94, 41, 49, 46, 30], ⟨167, true, (84091/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [52, 6, 88, 92, 99, 39, 50], ⟨16, true, (103299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 2, 84, 34, 101, 25, 100], ⟨26, true, (64821/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 80, 27, 88, 13, 41, 98], ⟨17, true, (52159/500000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (52159/500000)⟩, ⟨26, true, (64821/500000)⟩, ⟨16, true, (103299/1000000)⟩, ⟨167, true, (84091/500000)⟩, ⟨146, true, (216661/1000000)⟩, ⟨179, true, (30663/250000)⟩, ⟨169, true, (4967/25000)⟩, ⟨679, true, (54619/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [63, 46, 86, 44, 56, 12], ⟨456, false, (98343/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 81, 51, 40, 104, 50, 103], ⟨27, true, (108821/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [65, 82, 52, 41, 58, 15], ⟨347, false, (9237/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 9, 88, 89, 90, 22], ⟨356, true, (74767/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 10, 89, 90, 92, 33, 20], ⟨468, true, (75053/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 10, 86, 87, 0, 38, 36], ⟨678, true, (14221/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 40, 41, 86, 54, 8, 104], ⟨67, true, (15199/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [64, 83, 84, 42, 108, 33, 32], ⟨37, true, (74421/200000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (74421/200000)⟩, ⟨67, true, (15199/100000)⟩, ⟨678, true, (14221/100000)⟩, ⟨468, true, (75053/500000)⟩, ⟨356, true, (74767/500000)⟩, ⟨347, false, (9237/20000)⟩, ⟨27, true, (108821/500000)⟩, ⟨456, false, (98343/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 84, 85, 43, 95, 26, 55], ⟨137, true, (386529/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 85, 86, 44, 5, 20, 94], ⟨367, true, (104599/1000000)⟩⟩, ⟨.polynomial 0, [8, 110, 102], ⟨25, true, (201821/500000)⟩⟩, ⟨.polynomial 55, [111, 4, 89], ⟨56, true, (33799/100000)⟩⟩, ⟨.polynomial 88, [109, 103, 2], ⟨237, true, (290599/1000000)⟩⟩, ⟨.polynomial 1, [108, 106, 23], ⟨245, true, (72723/200000)⟩⟩, ⟨.polynomial 100, [109, 55, 18], ⟨124, true, (436567/1000000)⟩⟩, ⟨.polynomial 58, [110, 106, 24], ⟨247, true, (89711/250000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (89711/250000)⟩, ⟨124, true, (436567/1000000)⟩, ⟨245, true, (72723/200000)⟩, ⟨237, true, (290599/1000000)⟩, ⟨56, true, (33799/100000)⟩, ⟨25, true, (201821/500000)⟩, ⟨367, true, (104599/1000000)⟩, ⟨137, true, (386529/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [107, 53, 10], ⟨278, true, (336663/1000000)⟩⟩, ⟨.polynomial 62, [103, 28, 50], ⟨138, true, (330821/1000000)⟩⟩, ⟨.polynomial 63, [104, 103, 24], ⟨139, true, (9617/25000)⟩⟩, ⟨.polynomial 64, [101, 100, 24], ⟨149, true, (77163/250000)⟩⟩, ⟨.polynomial 65, [100, 98, 23], ⟨156, true, (177091/500000)⟩⟩, ⟨.polynomial 66, [99, 98, 28], ⟨569, true, (147619/500000)⟩⟩, ⟨.polynomial 6, [118, 116, 45, 65, 87], ⟨234, true, (8257/62500)⟩⟩, ⟨.polynomial 90, [124, 109, 37, 19, 86], ⟨36, true, (93329/1000000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (93329/1000000)⟩, ⟨234, true, (8257/62500)⟩, ⟨569, true, (147619/500000)⟩, ⟨156, true, (177091/500000)⟩, ⟨149, true, (77163/250000)⟩, ⟨139, true, (9617/25000)⟩, ⟨138, true, (330821/1000000)⟩, ⟨278, true, (336663/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨36, true, (93329/1000000)⟩, ⟨234, true, (8257/62500)⟩, ⟨569, true, (147619/500000)⟩, ⟨156, true, (177091/500000)⟩, ⟨149, true, (77163/250000)⟩, ⟨139, true, (9617/25000)⟩, ⟨138, true, (330821/1000000)⟩, ⟨278, true, (336663/1000000)⟩, ⟨247, true, (89711/250000)⟩, ⟨124, true, (436567/1000000)⟩, ⟨245, true, (72723/200000)⟩, ⟨237, true, (290599/1000000)⟩, ⟨56, true, (33799/100000)⟩, ⟨25, true, (201821/500000)⟩, ⟨367, true, (104599/1000000)⟩, ⟨137, true, (386529/1000000)⟩, ⟨37, true, (74421/200000)⟩, ⟨468, true, (75053/500000)⟩, ⟨347, false, (9237/20000)⟩, ⟨27, true, (108821/500000)⟩, ⟨456, false, (98343/250000)⟩, ⟨17, true, (52159/500000)⟩, ⟨26, true, (64821/500000)⟩, ⟨16, true, (103299/1000000)⟩, ⟨146, true, (216661/1000000)⟩, ⟨179, true, (30663/250000)⟩, ⟨169, true, (4967/25000)⟩, ⟨469, true, (202579/500000)⟩, ⟨368, true, (121923/1000000)⟩, ⟨134, false, (357163/500000)⟩, ⟨123, true, (127563/1000000)⟩, ⟨489, true, (70959/200000)⟩, ⟨145, true, (142837/500000)⟩, ⟨359, true, (186337/500000)⟩, ⟨349, true, (466599/1000000)⟩, ⟨128, true, (344257/1000000)⟩, ⟨45, true, (319647/1000000)⟩, ⟨379, true, (67423/500000)⟩, ⟨148, true, (119281/500000)⟩, ⟨568, true, (52737/250000)⟩, ⟨178, true, (10107/50000)⟩, ⟨69, true, (48463/250000)⟩, ⟨357, true, (36207/250000)⟩, ⟨47, true, (126973/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨135, false, (872809/1000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨345, true, (127191/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 37, 39, 40, 41, 43, 44, 46, 48, 52, 53, 56, 58, 62, 63, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [78, 6, 76, 75, 29], ⟨358, true, (74629/500000)⟩⟩, ⟨.polynomial 91, [77, 6, 35, 7, 30], ⟨389, true, (10647/40000)⟩⟩, ⟨.polynomial 68, [77, 16, 44, 76, 52], ⟨356, true, (149673/1000000)⟩⟩, ⟨.polynomial 69, [4, 75, 13, 79, 47], ⟨248, true, (75331/500000)⟩⟩, ⟨.polynomial 101, [14, 31, 87, 75, 61], ⟨456, true, (178699/1000000)⟩⟩, ⟨.polynomial 102, [94, 77, 41, 4, 63], ⟨345, true, (64119/500000)⟩⟩, ⟨.polynomial 103, [96, 21, 27, 36, 62], ⟨13, true, (57469/500000)⟩⟩, ⟨.polynomial 16, [97, 11, 94, 16, 62], ⟨14, true, (150463/1000000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (150463/1000000)⟩, ⟨13, true, (57469/500000)⟩, ⟨345, true, (64119/500000)⟩, ⟨456, true, (178699/1000000)⟩, ⟨248, true, (75331/500000)⟩, ⟨356, true, (149673/1000000)⟩, ⟨389, true, (10647/40000)⟩, ⟨358, true, (74629/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 104, [98, 48, 29, 43, 64], ⟨18, true, (15959/125000)⟩⟩, ⟨.polynomial 17, [2, 76, 96, 84, 58], ⟨15, true, (113403/1000000)⟩⟩, ⟨.polynomial 92, [93, 13, 91, 34, 30], ⟨126, true, (134957/1000000)⟩⟩, ⟨.polynomial 71, [94, 13, 92, 38, 31], ⟨269, true, (33117/200000)⟩⟩, ⟨.polynomial 72, [55, 92, 100, 20, 74], ⟨457, true, (104031/1000000)⟩⟩, ⟨.polynomial 93, [32, 83, 34, 21, 69], ⟨47, true, (134587/1000000)⟩⟩, ⟨.polynomial 105, [25, 83, 22, 51, 32], ⟨279, true, (163287/1000000)⟩⟩, ⟨.polynomial 94, [26, 83, 95, 30, 71], ⟨357, true, (146951/1000000)⟩⟩]
def state33 : List Endpoint := [⟨357, true, (146951/1000000)⟩, ⟨279, true, (163287/1000000)⟩, ⟨47, true, (134587/1000000)⟩, ⟨457, true, (104031/1000000)⟩, ⟨269, true, (33117/200000)⟩, ⟨126, true, (134957/1000000)⟩, ⟨15, true, (113403/1000000)⟩, ⟨18, true, (15959/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [24, 80, 23, 85, 70], ⟨478, true, (34667/200000)⟩⟩, ⟨.polynomial 106, [97, 57, 24, 85, 73], ⟨578, true, (29233/250000)⟩⟩, ⟨.polynomial 23, [14, 59, 49, 40, 100, 104, 71], ⟨46, true, (40027/250000)⟩⟩, ⟨.polynomial 73, [86, 19, 24, 31, 52, 42, 70], ⟨69, true, (25377/125000)⟩⟩, ⟨.polynomial 74, [92, 105, 19, 103, 96, 101, 64], ⟨268, true, (25473/250000)⟩⟩, ⟨.polynomial 75, [17, 94, 52, 106, 103, 49, 74], ⟨346, true, (75401/500000)⟩⟩, ⟨.polynomial 96, [98, 47, 53, 37, 20, 92, 74], ⟨178, true, (13179/62500)⟩⟩, ⟨.polynomial 78, [98, 109, 13, 51, 16, 62, 83], ⟨168, true, (117567/1000000)⟩⟩]
def state34 : List Endpoint := [⟨168, true, (117567/1000000)⟩, ⟨178, true, (13179/62500)⟩, ⟨346, true, (75401/500000)⟩, ⟨268, true, (25473/250000)⟩, ⟨69, true, (25377/125000)⟩, ⟨46, true, (40027/250000)⟩, ⟨578, true, (29233/250000)⟩, ⟨478, true, (34667/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [18, 0, 56, 52, 99, 41, 53], ⟨568, true, (2157/10000)⟩⟩, ⟨.polynomial 80, [63, 98, 31, 52, 101, 51, 54], ⟨689, true, (244563/1000000)⟩⟩, ⟨.polynomial 34, [115, 51, 16, 63, 19, 91, 77], ⟨79, true, (31823/250000)⟩⟩, ⟨.polynomial 107, [36, 91, 62, 96, 23, 52, 81], ⟨148, true, (122059/500000)⟩⟩, ⟨.polynomial 36, [103, 92, 34, 93, 27, 53, 74], ⟨379, true, (6787/50000)⟩⟩, ⟨.polynomial 37, [51, 10, 112], ⟨24, true, (1531/4000)⟩⟩, ⟨.polynomial 97, [30, 116, 58], ⟨38, true, (77063/250000)⟩⟩, ⟨.polynomial 81, [31, 11, 104], ⟨39, true, (77869/200000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (77869/200000)⟩, ⟨38, true, (77063/250000)⟩, ⟨24, true, (1531/4000)⟩, ⟨379, true, (6787/50000)⟩, ⟨148, true, (122059/500000)⟩, ⟨79, true, (31823/250000)⟩, ⟨689, true, (244563/1000000)⟩, ⟨568, true, (2157/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨39, true, (77869/200000)⟩, ⟨38, true, (77063/250000)⟩, ⟨24, true, (1531/4000)⟩, ⟨379, true, (6787/50000)⟩, ⟨148, true, (122059/500000)⟩, ⟨79, true, (31823/250000)⟩, ⟨689, true, (244563/1000000)⟩, ⟨568, true, (2157/10000)⟩, ⟨168, true, (117567/1000000)⟩, ⟨178, true, (13179/62500)⟩, ⟨346, true, (75401/500000)⟩, ⟨268, true, (25473/250000)⟩, ⟨69, true, (25377/125000)⟩, ⟨46, true, (40027/250000)⟩, ⟨578, true, (29233/250000)⟩, ⟨478, true, (34667/200000)⟩, ⟨357, true, (146951/1000000)⟩, ⟨279, true, (163287/1000000)⟩, ⟨47, true, (134587/1000000)⟩, ⟨457, true, (104031/1000000)⟩, ⟨269, true, (33117/200000)⟩, ⟨126, true, (134957/1000000)⟩, ⟨15, true, (113403/1000000)⟩, ⟨18, true, (15959/125000)⟩, ⟨14, true, (150463/1000000)⟩, ⟨13, true, (57469/500000)⟩, ⟨345, true, (64119/500000)⟩, ⟨456, true, (178699/1000000)⟩, ⟨248, true, (75331/500000)⟩, ⟨356, true, (149673/1000000)⟩, ⟨36, true, (93329/1000000)⟩, ⟨234, true, (8257/62500)⟩, ⟨156, true, (177091/500000)⟩, ⟨139, true, (9617/25000)⟩, ⟨247, true, (89711/250000)⟩, ⟨56, true, (33799/100000)⟩, ⟨25, true, (201821/500000)⟩, ⟨367, true, (104599/1000000)⟩, ⟨137, true, (386529/1000000)⟩, ⟨37, true, (74421/200000)⟩, ⟨17, true, (52159/500000)⟩, ⟨26, true, (64821/500000)⟩, ⟨146, true, (216661/1000000)⟩, ⟨368, true, (121923/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 37, 40, 44, 45, 46, 47, 48, 53, 54, 56, 60, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [18, 86, 19], ⟨45, true, (165809/500000)⟩⟩, ⟨.polynomial 40, [19, 6, 69], ⟨49, true, (354879/1000000)⟩⟩, ⟨.polynomial 82, [85, 22, 74], ⟨239, true, (70317/200000)⟩⟩, ⟨.polynomial 42, [84, 82, 30], ⟨245, true, (364699/1000000)⟩⟩, ⟨.polynomial 108, [85, 25, 46], ⟨124, true, (222309/500000)⟩⟩, ⟨.polynomial 109, [86, 61, 25], ⟨469, false, (38389/62500)⟩⟩, ⟨.polynomial 98, [27, 17, 14], ⟨128, true, (22151/62500)⟩⟩, ⟨.polynomial 85, [17, 80, 49], ⟨134, true, (460463/1000000)⟩⟩]
def state36 : List Endpoint := [⟨134, true, (460463/1000000)⟩, ⟨128, true, (22151/62500)⟩, ⟨469, false, (38389/62500)⟩, ⟨124, true, (222309/500000)⟩, ⟨245, true, (364699/1000000)⟩, ⟨239, true, (70317/200000)⟩, ⟨49, true, (354879/1000000)⟩, ⟨45, true, (165809/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 86, [84, 11, 76], ⟨349, true, (467493/1000000)⟩⟩, ⟨.polynomial 45, [25, 12, 73], ⟨359, true, (375691/1000000)⟩⟩, ⟨.polynomial 46, [83, 53, 18], ⟨138, true, (33249/100000)⟩⟩, ⟨.polynomial 87, [30, 80, 78], ⟨145, true, (290031/1000000)⟩⟩, ⟨.polynomial 48, [27, 80, 75], ⟨489, true, (71867/200000)⟩⟩, ⟨.polynomial 99, [44], ⟨123, true, (8257/62500)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (709969/1000000)⟩⟩, ⟨.polynomial 50, [7], ⟨145, false, (539537/1000000)⟩⟩]
def state37 : List Endpoint := [⟨145, false, (539537/1000000)⟩, ⟨134, false, (709969/1000000)⟩, ⟨123, true, (8257/62500)⟩, ⟨489, true, (71867/200000)⟩, ⟨145, true, (290031/1000000)⟩, ⟨138, true, (33249/100000)⟩, ⟨359, true, (375691/1000000)⟩, ⟨349, true, (467493/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [42], ⟨135, false, (435881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 98, 30, 58, 18, 99, 92], ⟨368, true, (30503/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 29, 102, 59, 42, 13, 22], ⟨146, true, (55113/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 30, 103, 60, 37, 53, 34], ⟨467, true, (45111/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [80, 31, 104, 61, 18, 100, 7], ⟨469, true, (411787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [81, 32, 105, 62, 26, 38, 84], ⟨679, true, (55387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 51, 57, 52, 107, 55, 88], ⟨169, true, (205951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 39, 109, 62, 45, 97], ⟨157, true, (1163/12500)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (1163/12500)⟩, ⟨169, true, (205951/1000000)⟩, ⟨679, true, (55387/500000)⟩, ⟨469, true, (411787/1000000)⟩, ⟨467, true, (45111/250000)⟩, ⟨146, true, (55113/250000)⟩, ⟨368, true, (30503/250000)⟩, ⟨135, false, (435881/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 40, 110, 63, 109, 57, 90], ⟨179, true, (124079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 7, 109, 55, 65, 63, 34], ⟨167, true, (85787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 5, 46, 107, 114, 50, 111], ⟨16, true, (103901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [83, 6, 47, 108, 23, 97], ⟨456, true, (45493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 101, 38, 117, 30, 116], ⟨26, true, (65477/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 61, 102, 58, 73, 13], ⟨456, false, (387097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 6, 68, 46, 119, 66, 118], ⟨27, true, (46147/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 7, 69, 47, 75, 16], ⟨347, false, (227541/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, false, (227541/500000)⟩, ⟨27, true, (46147/200000)⟩, ⟨456, false, (387097/1000000)⟩, ⟨26, true, (65477/500000)⟩, ⟨456, true, (45493/250000)⟩, ⟨16, true, (103901/1000000)⟩, ⟨167, true, (85787/500000)⟩, ⟨179, true, (124079/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [82, 6, 69, 105, 106, 48], ⟨356, true, (2344/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [82, 10, 105, 106, 108, 37, 20], ⟨468, true, (151521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [82, 9, 102, 103, 0, 42, 40], ⟨678, true, (29097/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [82, 98, 103, 50, 59, 58, 120], ⟨17, true, (105481/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [83, 99, 104, 51, 46, 18, 108], ⟨367, true, (2619/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [83, 46, 51, 13, 72, 10, 121], ⟨67, true, (78121/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 101, 102, 52, 125, 39, 38], ⟨37, true, (374449/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 102, 103, 53, 113, 28, 72], ⟨137, true, (6101/15625)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (6101/15625)⟩, ⟨37, true, (374449/1000000)⟩, ⟨67, true, (78121/500000)⟩, ⟨367, true, (2619/25000)⟩, ⟨17, true, (105481/1000000)⟩, ⟨678, true, (29097/200000)⟩, ⟨468, true, (151521/1000000)⟩, ⟨356, true, (2344/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨137, true, (6101/15625)⟩, ⟨37, true, (374449/1000000)⟩, ⟨67, true, (78121/500000)⟩, ⟨367, true, (2619/25000)⟩, ⟨17, true, (105481/1000000)⟩, ⟨678, true, (29097/200000)⟩, ⟨468, true, (151521/1000000)⟩, ⟨356, true, (2344/15625)⟩, ⟨347, false, (227541/500000)⟩, ⟨27, true, (46147/200000)⟩, ⟨456, false, (387097/1000000)⟩, ⟨26, true, (65477/500000)⟩, ⟨456, true, (45493/250000)⟩, ⟨16, true, (103901/1000000)⟩, ⟨167, true, (85787/500000)⟩, ⟨179, true, (124079/1000000)⟩, ⟨157, true, (1163/12500)⟩, ⟨169, true, (205951/1000000)⟩, ⟨679, true, (55387/500000)⟩, ⟨469, true, (411787/1000000)⟩, ⟨467, true, (45111/250000)⟩, ⟨146, true, (55113/250000)⟩, ⟨368, true, (30503/250000)⟩, ⟨135, false, (435881/500000)⟩, ⟨134, false, (709969/1000000)⟩, ⟨123, true, (8257/62500)⟩, ⟨489, true, (71867/200000)⟩, ⟨359, true, (375691/1000000)⟩, ⟨349, true, (467493/1000000)⟩, ⟨128, true, (22151/62500)⟩, ⟨469, false, (38389/62500)⟩, ⟨239, true, (70317/200000)⟩, ⟨45, true, (165809/500000)⟩, ⟨379, true, (6787/50000)⟩, ⟨148, true, (122059/500000)⟩, ⟨689, true, (244563/1000000)⟩, ⟨568, true, (2157/10000)⟩, ⟨168, true, (117567/1000000)⟩, ⟨178, true, (13179/62500)⟩, ⟨268, true, (25473/250000)⟩, ⟨69, true, (25377/125000)⟩, ⟨357, true, (146951/1000000)⟩, ⟨47, true, (134587/1000000)⟩, ⟨457, true, (104031/1000000)⟩, ⟨126, true, (134957/1000000)⟩, ⟨13, true, (57469/500000)⟩, ⟨345, true, (64119/500000)⟩, ⟨248, true, (75331/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 33, 34, 37, 39, 43, 44, 46, 47, 48, 49, 51, 52, 56, 58, 59, 61, 65, 66, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [9, 89, 81], ⟨25, true, (83347/200000)⟩⟩, ⟨.polynomial 55, [90, 3, 70], ⟨56, true, (171121/500000)⟩⟩, ⟨.polynomial 88, [88, 82, 5], ⟨237, true, (7269/25000)⟩⟩, ⟨.polynomial 1, [87, 85, 15], ⟨245, true, (91993/250000)⟩⟩, ⟨.polynomial 100, [88, 48, 25], ⟨124, true, (448409/1000000)⟩⟩, ⟨.polynomial 58, [89, 85, 25], ⟨247, true, (91611/250000)⟩⟩, ⟨.polynomial 59, [86, 45, 11], ⟨278, true, (340377/1000000)⟩⟩, ⟨.polynomial 62, [83, 29, 44], ⟨138, true, (332579/1000000)⟩⟩]
def state41 : List Endpoint := [⟨138, true, (332579/1000000)⟩, ⟨278, true, (340377/1000000)⟩, ⟨247, true, (91611/250000)⟩, ⟨124, true, (448409/1000000)⟩, ⟨245, true, (91993/250000)⟩, ⟨237, true, (7269/25000)⟩, ⟨56, true, (171121/500000)⟩, ⟨25, true, (83347/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [84, 83, 25], ⟨139, true, (391951/1000000)⟩⟩, ⟨.polynomial 110, [52, 81, 25], ⟨145, true, (290071/1000000)⟩⟩, ⟨.polynomial 64, [82, 81, 25], ⟨149, true, (310079/1000000)⟩⟩, ⟨.polynomial 65, [27, 80, 25], ⟨156, true, (178807/500000)⟩⟩, ⟨.polynomial 66, [81, 80, 30], ⟨569, true, (148387/500000)⟩⟩, ⟨.polynomial 6, [98, 96, 44, 60, 69], ⟨234, true, (134637/1000000)⟩⟩, ⟨.polynomial 90, [104, 90, 59, 21, 37], ⟨36, true, (18763/200000)⟩⟩, ⟨.polynomial 67, [61, 7, 93, 92, 39], ⟨358, true, (7549/50000)⟩⟩]
def state42 : List Endpoint := [⟨358, true, (7549/50000)⟩, ⟨36, true, (18763/200000)⟩, ⟨234, true, (134637/1000000)⟩, ⟨569, true, (148387/500000)⟩, ⟨156, true, (178807/500000)⟩, ⟨149, true, (310079/1000000)⟩, ⟨145, true, (290071/1000000)⟩, ⟨139, true, (391951/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 91, [94, 7, 44, 8, 40], ⟨389, true, (54067/200000)⟩⟩, ⟨.polynomial 68, [94, 20, 58, 93, 71], ⟨356, true, (150211/1000000)⟩⟩, ⟨.polynomial 69, [4, 92, 14, 96, 66], ⟨248, true, (152753/1000000)⟩⟩, ⟨.polynomial 101, [15, 38, 103, 92, 79], ⟨456, true, (45879/250000)⟩⟩, ⟨.polynomial 102, [110, 94, 52, 4, 81], ⟨345, true, (32733/250000)⟩⟩, ⟨.polynomial 103, [112, 21, 25, 46, 80], ⟨13, true, (58629/500000)⟩⟩, ⟨.polynomial 16, [113, 11, 110, 17, 80], ⟨14, true, (76571/500000)⟩⟩, ⟨.polynomial 104, [114, 61, 27, 52, 82], ⟨18, true, (133/1000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (133/1000)⟩, ⟨14, true, (76571/500000)⟩, ⟨13, true, (58629/500000)⟩, ⟨345, true, (32733/250000)⟩, ⟨456, true, (45879/250000)⟩, ⟨248, true, (152753/1000000)⟩, ⟨356, true, (150211/1000000)⟩, ⟨389, true, (54067/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 17, [2, 94, 112, 101, 77], ⟨15, true, (1777/15625)⟩⟩, ⟨.polynomial 92, [109, 13, 107, 46, 35], ⟨126, true, (434/3125)⟩⟩, ⟨.polynomial 71, [110, 13, 108, 45, 36], ⟨269, true, (170231/1000000)⟩⟩, ⟨.polynomial 72, [69, 108, 116, 21, 92], ⟨457, true, (107289/1000000)⟩⟩, ⟨.polynomial 93, [37, 100, 32, 22, 87], ⟨47, true, (140273/1000000)⟩⟩, ⟨.polynomial 105, [26, 100, 23, 62, 37], ⟨279, true, (2109/12500)⟩⟩, ⟨.polynomial 94, [27, 46, 111, 30, 89], ⟨357, true, (147867/1000000)⟩⟩, ⟨.polynomial 18, [25, 98, 24, 102, 88], ⟨478, true, (35231/200000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (35231/200000)⟩, ⟨357, true, (147867/1000000)⟩, ⟨279, true, (2109/12500)⟩, ⟨47, true, (140273/1000000)⟩, ⟨457, true, (107289/1000000)⟩, ⟨269, true, (170231/1000000)⟩, ⟨126, true, (434/3125)⟩, ⟨15, true, (1777/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [13, 72, 58, 43, 115, 119, 88], ⟨46, true, (163391/1000000)⟩⟩, ⟨.polynomial 73, [103, 18, 24, 31, 60, 46, 56], ⟨69, true, (208659/1000000)⟩⟩, ⟨.polynomial 74, [108, 120, 18, 118, 112, 116, 82], ⟨268, true, (20483/200000)⟩⟩, ⟨.polynomial 111, [126, 38, 39, 121, 44, 111, 94], ⟨36, true, (95701/1000000)⟩⟩, ⟨.polynomial 75, [17, 111, 62, 122, 119, 58, 92], ⟨346, true, (7579/50000)⟩⟩, ⟨.polynomial 112, [43, 105, 72, 9, 63, 106, 67], ⟨578, true, (120067/1000000)⟩⟩, ⟨.polynomial 96, [116, 53, 64, 38, 21, 110, 93], ⟨178, true, (26919/125000)⟩⟩, ⟨.polynomial 78, [116, 126, 14, 61, 17, 75, 102], ⟨168, true, (14853/125000)⟩⟩]
def state45 : List Endpoint := [⟨168, true, (14853/125000)⟩, ⟨178, true, (26919/125000)⟩, ⟨578, true, (120067/1000000)⟩, ⟨346, true, (7579/50000)⟩, ⟨36, true, (95701/1000000)⟩, ⟨268, true, (20483/200000)⟩, ⟨69, true, (208659/1000000)⟩, ⟨46, true, (163391/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨168, true, (14853/125000)⟩, ⟨178, true, (26919/125000)⟩, ⟨578, true, (120067/1000000)⟩, ⟨346, true, (7579/50000)⟩, ⟨36, true, (95701/1000000)⟩, ⟨268, true, (20483/200000)⟩, ⟨69, true, (208659/1000000)⟩, ⟨46, true, (163391/1000000)⟩, ⟨478, true, (35231/200000)⟩, ⟨357, true, (147867/1000000)⟩, ⟨279, true, (2109/12500)⟩, ⟨47, true, (140273/1000000)⟩, ⟨457, true, (107289/1000000)⟩, ⟨269, true, (170231/1000000)⟩, ⟨126, true, (434/3125)⟩, ⟨15, true, (1777/15625)⟩, ⟨18, true, (133/1000)⟩, ⟨14, true, (76571/500000)⟩, ⟨13, true, (58629/500000)⟩, ⟨345, true, (32733/250000)⟩, ⟨456, true, (45879/250000)⟩, ⟨248, true, (152753/1000000)⟩, ⟨356, true, (150211/1000000)⟩, ⟨358, true, (7549/50000)⟩, ⟨234, true, (134637/1000000)⟩, ⟨156, true, (178807/500000)⟩, ⟨145, true, (290071/1000000)⟩, ⟨139, true, (391951/1000000)⟩, ⟨138, true, (332579/1000000)⟩, ⟨247, true, (91611/250000)⟩, ⟨124, true, (448409/1000000)⟩, ⟨56, true, (171121/500000)⟩, ⟨25, true, (83347/200000)⟩, ⟨137, true, (6101/15625)⟩, ⟨37, true, (374449/1000000)⟩, ⟨17, true, (105481/1000000)⟩, ⟨468, true, (151521/1000000)⟩, ⟨26, true, (65477/500000)⟩, ⟨179, true, (124079/1000000)⟩, ⟨157, true, (1163/12500)⟩, ⟨169, true, (205951/1000000)⟩, ⟨469, true, (411787/1000000)⟩, ⟨146, true, (55113/250000)⟩, ⟨368, true, (30503/250000)⟩, ⟨135, false, (435881/500000)⟩, ⟨134, false, (709969/1000000)⟩, ⟨128, true, (22151/62500)⟩, ⟨379, true, (6787/50000)⟩, ⟨148, true, (122059/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 31, 32, 34, 35, 38, 39, 40, 41, 44, 46, 51, 55, 56, 57, 59, 61, 62, 63, 64, 69, 73, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 79, [19, 0, 26, 43, 78, 36, 45], ⟨568, true, (54969/250000)⟩⟩, ⟨.polynomial 80, [49, 77, 29, 42, 80, 41, 46], ⟨689, true, (251853/1000000)⟩⟩, ⟨.polynomial 34, [93, 40, 17, 49, 20, 71, 46], ⟨79, true, (25799/200000)⟩⟩, ⟨.polynomial 107, [33, 71, 49, 75, 24, 41, 61], ⟨148, true, (250873/1000000)⟩⟩, ⟨.polynomial 36, [82, 72, 32, 73, 27, 42, 55], ⟨379, true, (27289/200000)⟩⟩, ⟨.polynomial 37, [42, 12, 90], ⟨24, true, (77469/200000)⟩⟩, ⟨.polynomial 97, [10, 94, 49], ⟨38, true, (310713/1000000)⟩⟩, ⟨.polynomial 81, [11, 13, 83], ⟨39, true, (4967/12500)⟩⟩]
def state46 : List Endpoint := [⟨39, true, (4967/12500)⟩, ⟨38, true, (310713/1000000)⟩, ⟨24, true, (77469/200000)⟩, ⟨379, true, (27289/200000)⟩, ⟨148, true, (250873/1000000)⟩, ⟨79, true, (25799/200000)⟩, ⟨689, true, (251853/1000000)⟩, ⟨568, true, (54969/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [19, 98, 20], ⟨45, true, (170281/500000)⟩⟩, ⟨.polynomial 40, [20, 6, 81], ⟨49, true, (90567/250000)⟩⟩, ⟨.polynomial 82, [97, 23, 86], ⟨239, true, (356231/1000000)⟩⟩, ⟨.polynomial 42, [96, 94, 31], ⟨245, true, (92379/250000)⟩⟩, ⟨.polynomial 108, [97, 26, 54], ⟨124, true, (113083/250000)⟩⟩, ⟨.polynomial 109, [98, 74, 26], ⟨469, false, (304789/500000)⟩⟩, ⟨.polynomial 98, [28, 19, 14], ⟨128, true, (360119/1000000)⟩⟩, ⟨.polynomial 85, [18, 92, 57], ⟨134, true, (58129/125000)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (58129/125000)⟩, ⟨128, true, (360119/1000000)⟩, ⟨469, false, (304789/500000)⟩, ⟨124, true, (113083/250000)⟩, ⟨245, true, (92379/250000)⟩, ⟨239, true, (356231/1000000)⟩, ⟨49, true, (90567/250000)⟩, ⟨45, true, (170281/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 86, [96, 11, 88], ⟨349, true, (234099/500000)⟩⟩, ⟨.polynomial 45, [26, 12, 86], ⟨359, true, (11791/31250)⟩⟩, ⟨.polynomial 46, [95, 61, 18], ⟨138, true, (83459/250000)⟩⟩, ⟨.polynomial 87, [31, 92, 58], ⟨145, true, (293329/1000000)⟩⟩, ⟨.polynomial 48, [28, 92, 88], ⟨489, true, (72431/200000)⟩⟩, ⟨.polynomial 99, [45], ⟨123, true, (134637/1000000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (706671/1000000)⟩⟩, ⟨.polynomial 50, [7], ⟨145, false, (66871/125000)⟩⟩]
def state48 : List Endpoint := [⟨145, false, (66871/125000)⟩, ⟨134, false, (706671/1000000)⟩, ⟨123, true, (134637/1000000)⟩, ⟨489, true, (72431/200000)⟩, ⟨145, true, (293329/1000000)⟩, ⟨138, true, (83459/250000)⟩, ⟨359, true, (11791/31250)⟩, ⟨349, true, (234099/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [43], ⟨135, false, (217267/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [92, 110, 32, 62, 18, 111, 104], ⟨368, true, (122343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 31, 114, 63, 43, 13, 22], ⟨146, true, (1801/8000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 32, 115, 64, 38, 56, 35], ⟨467, true, (18587/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 33, 116, 65, 18, 112, 7], ⟨469, true, (416861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [94, 34, 117, 66, 26, 39, 97], ⟨679, true, (11201/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 52, 61, 34, 119, 57, 101], ⟨169, true, (210223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 40, 121, 65, 46, 109], ⟨157, true, (46607/500000)⟩⟩]
def state49 : List Endpoint := [⟨157, true, (46607/500000)⟩, ⟨169, true, (210223/1000000)⟩, ⟨679, true, (11201/100000)⟩, ⟨469, true, (416861/1000000)⟩, ⟨467, true, (18587/100000)⟩, ⟨146, true, (1801/8000)⟩, ⟨368, true, (122343/1000000)⟩, ⟨135, false, (217267/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 41, 122, 66, 121, 59, 103], ⟨179, true, (124853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [96, 7, 121, 37, 68, 66, 34], ⟨167, true, (87139/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [95, 5, 47, 119, 126, 51, 123], ⟨16, true, (104729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [96, 6, 48, 120, 23, 109], ⟨456, true, (186393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 113, 39, 129, 30, 128], ⟨26, true, (16467/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 62, 114, 59, 86, 13], ⟨456, false, (383503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 6, 71, 47, 131, 70, 130], ⟨27, true, (238451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 7, 72, 48, 88, 16], ⟨347, false, (225429/500000)⟩⟩]
def state50 : List Endpoint := [⟨347, false, (225429/500000)⟩, ⟨27, true, (238451/1000000)⟩, ⟨456, false, (383503/1000000)⟩, ⟨26, true, (16467/125000)⟩, ⟨456, true, (186393/1000000)⟩, ⟨16, true, (104729/1000000)⟩, ⟨167, true, (87139/500000)⟩, ⟨179, true, (124853/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨347, false, (225429/500000)⟩, ⟨27, true, (238451/1000000)⟩, ⟨456, false, (383503/1000000)⟩, ⟨26, true, (16467/125000)⟩, ⟨456, true, (186393/1000000)⟩, ⟨16, true, (104729/1000000)⟩, ⟨167, true, (87139/500000)⟩, ⟨179, true, (124853/1000000)⟩, ⟨157, true, (46607/500000)⟩, ⟨169, true, (210223/1000000)⟩, ⟨679, true, (11201/100000)⟩, ⟨469, true, (416861/1000000)⟩, ⟨467, true, (18587/100000)⟩, ⟨146, true, (1801/8000)⟩, ⟨368, true, (122343/1000000)⟩, ⟨135, false, (217267/250000)⟩, ⟨134, false, (706671/1000000)⟩, ⟨123, true, (134637/1000000)⟩, ⟨489, true, (72431/200000)⟩, ⟨138, true, (83459/250000)⟩, ⟨359, true, (11791/31250)⟩, ⟨349, true, (234099/500000)⟩, ⟨128, true, (360119/1000000)⟩, ⟨469, false, (304789/500000)⟩, ⟨239, true, (356231/1000000)⟩, ⟨45, true, (170281/500000)⟩, ⟨39, true, (4967/12500)⟩, ⟨38, true, (310713/1000000)⟩, ⟨379, true, (27289/200000)⟩, ⟨148, true, (250873/1000000)⟩, ⟨689, true, (251853/1000000)⟩, ⟨568, true, (54969/250000)⟩, ⟨168, true, (14853/125000)⟩, ⟨178, true, (26919/125000)⟩, ⟨578, true, (120067/1000000)⟩, ⟨346, true, (7579/50000)⟩, ⟨36, true, (95701/1000000)⟩, ⟨268, true, (20483/200000)⟩, ⟨69, true, (208659/1000000)⟩, ⟨478, true, (35231/200000)⟩, ⟨357, true, (147867/1000000)⟩, ⟨47, true, (140273/1000000)⟩, ⟨457, true, (107289/1000000)⟩, ⟨126, true, (434/3125)⟩, ⟨18, true, (133/1000)⟩, ⟨14, true, (76571/500000)⟩, ⟨345, true, (32733/250000)⟩, ⟨248, true, (152753/1000000)⟩, ⟨139, true, (391951/1000000)⟩, ⟨56, true, (171121/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 29, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 59, 61, 67, 71, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [55, 9, 77, 78, 80, 29, 18], ⟨468, true, (4777/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 8, 74, 75, 0, 33, 31], ⟨678, true, (18473/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [55, 71, 75, 41, 47, 46, 92], ⟨17, true, (53283/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 72, 76, 42, 38, 17, 80], ⟨367, true, (10491/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [56, 37, 38, 12, 53, 9, 93], ⟨67, true, (158809/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 74, 75, 39, 97, 32, 31], ⟨37, true, (1181/3125)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 75, 76, 40, 85, 25, 54], ⟨137, true, (78581/200000)⟩⟩, ⟨.polynomial 0, [8, 98, 90], ⟨25, true, (424451/1000000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (424451/1000000)⟩, ⟨137, true, (78581/200000)⟩, ⟨37, true, (1181/3125)⟩, ⟨67, true, (158809/1000000)⟩, ⟨367, true, (10491/100000)⟩, ⟨17, true, (53283/500000)⟩, ⟨678, true, (18473/125000)⟩, ⟨468, true, (4777/31250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [99, 3, 79], ⟨56, true, (344809/1000000)⟩⟩, ⟨.polynomial 88, [97, 91, 5], ⟨237, true, (29091/100000)⟩⟩, ⟨.polynomial 1, [96, 94, 14], ⟨245, true, (372393/1000000)⟩⟩, ⟨.polynomial 100, [97, 54, 24], ⟨124, true, (91401/200000)⟩⟩, ⟨.polynomial 58, [98, 94, 24], ⟨247, true, (37187/100000)⟩⟩, ⟨.polynomial 59, [95, 50, 11], ⟨278, true, (343199/1000000)⟩⟩, ⟨.polynomial 62, [92, 28, 46], ⟨138, true, (334167/1000000)⟩⟩, ⟨.polynomial 63, [93, 92, 24], ⟨139, true, (396223/1000000)⟩⟩]
def state52 : List Endpoint := [⟨139, true, (396223/1000000)⟩, ⟨138, true, (334167/1000000)⟩, ⟨278, true, (343199/1000000)⟩, ⟨247, true, (37187/100000)⟩, ⟨124, true, (91401/200000)⟩, ⟨245, true, (372393/1000000)⟩, ⟨237, true, (29091/100000)⟩, ⟨56, true, (344809/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 110, [58, 90, 24], ⟨145, true, (293503/1000000)⟩⟩, ⟨.polynomial 64, [91, 90, 24], ⟨149, true, (310853/1000000)⟩⟩, ⟨.polynomial 65, [26, 89, 24], ⟨156, true, (90123/250000)⟩⟩, ⟨.polynomial 66, [90, 89, 29], ⟨569, true, (29801/100000)⟩⟩, ⟨.polynomial 6, [107, 105, 44, 67, 78], ⟨234, true, (34073/250000)⟩⟩, ⟨.polynomial 67, [67, 6, 101, 100, 37], ⟨358, true, (76623/500000)⟩⟩, ⟨.polynomial 91, [102, 6, 43, 7, 38], ⟨389, true, (273543/1000000)⟩⟩, ⟨.polynomial 68, [102, 19, 63, 101, 79], ⟨356, true, (7527/50000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (7527/50000)⟩, ⟨389, true, (273543/1000000)⟩, ⟨358, true, (76623/500000)⟩, ⟨234, true, (34073/250000)⟩, ⟨569, true, (29801/100000)⟩, ⟨156, true, (90123/250000)⟩, ⟨149, true, (310853/1000000)⟩, ⟨145, true, (293503/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [3, 100, 13, 104, 74], ⟨248, true, (773/5000)⟩⟩, ⟨.polynomial 101, [14, 36, 111, 100, 87], ⟨456, true, (187767/1000000)⟩⟩, ⟨.polynomial 102, [118, 102, 51, 4, 89], ⟨345, true, (33339/250000)⟩⟩, ⟨.polynomial 103, [120, 20, 24, 44, 88], ⟨13, true, (19/160)⟩⟩, ⟨.polynomial 16, [121, 10, 118, 16, 88], ⟨14, true, (77517/500000)⟩⟩, ⟨.polynomial 104, [122, 62, 26, 51, 90], ⟨18, true, (13629/100000)⟩⟩, ⟨.polynomial 17, [2, 102, 120, 109, 85], ⟨15, true, (113937/1000000)⟩⟩, ⟨.polynomial 92, [117, 12, 115, 44, 33], ⟨126, true, (35503/250000)⟩⟩]
def state54 : List Endpoint := [⟨126, true, (35503/250000)⟩, ⟨15, true, (113937/1000000)⟩, ⟨18, true, (13629/100000)⟩, ⟨14, true, (77517/500000)⟩, ⟨13, true, (19/160)⟩, ⟨345, true, (33339/250000)⟩, ⟨456, true, (187767/1000000)⟩, ⟨248, true, (773/5000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 71, [118, 12, 116, 43, 34], ⟨269, true, (173357/1000000)⟩⟩, ⟨.polynomial 72, [74, 116, 124, 20, 100], ⟨457, true, (27417/250000)⟩⟩, ⟨.polynomial 93, [35, 108, 31, 21, 95], ⟨47, true, (5769/40000)⟩⟩, ⟨.polynomial 105, [25, 108, 22, 63, 35], ⟨279, true, (172547/1000000)⟩⟩, ⟨.polynomial 94, [26, 44, 119, 29, 97], ⟨357, true, (37137/250000)⟩⟩, ⟨.polynomial 18, [24, 106, 23, 110, 96], ⟨478, true, (178211/1000000)⟩⟩, ⟨.polynomial 23, [13, 76, 56, 41, 123, 127, 96], ⟨46, true, (2587/15625)⟩⟩, ⟨.polynomial 73, [111, 75, 23, 30, 59, 44, 54], ⟨69, true, (106457/500000)⟩⟩]
def state55 : List Endpoint := [⟨69, true, (106457/500000)⟩, ⟨46, true, (2587/15625)⟩, ⟨478, true, (178211/1000000)⟩, ⟨357, true, (37137/250000)⟩, ⟨279, true, (172547/1000000)⟩, ⟨47, true, (5769/40000)⟩, ⟨457, true, (27417/250000)⟩, ⟨269, true, (173357/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨69, true, (106457/500000)⟩, ⟨46, true, (2587/15625)⟩, ⟨478, true, (178211/1000000)⟩, ⟨357, true, (37137/250000)⟩, ⟨279, true, (172547/1000000)⟩, ⟨47, true, (5769/40000)⟩, ⟨457, true, (27417/250000)⟩, ⟨269, true, (173357/1000000)⟩, ⟨126, true, (35503/250000)⟩, ⟨15, true, (113937/1000000)⟩, ⟨18, true, (13629/100000)⟩, ⟨14, true, (77517/500000)⟩, ⟨13, true, (19/160)⟩, ⟨345, true, (33339/250000)⟩, ⟨456, true, (187767/1000000)⟩, ⟨248, true, (773/5000)⟩, ⟨356, true, (7527/50000)⟩, ⟨389, true, (273543/1000000)⟩, ⟨358, true, (76623/500000)⟩, ⟨234, true, (34073/250000)⟩, ⟨156, true, (90123/250000)⟩, ⟨145, true, (293503/1000000)⟩, ⟨139, true, (396223/1000000)⟩, ⟨138, true, (334167/1000000)⟩, ⟨247, true, (37187/100000)⟩, ⟨124, true, (91401/200000)⟩, ⟨56, true, (344809/1000000)⟩, ⟨25, true, (424451/1000000)⟩, ⟨137, true, (78581/200000)⟩, ⟨37, true, (1181/3125)⟩, ⟨367, true, (10491/100000)⟩, ⟨17, true, (53283/500000)⟩, ⟨468, true, (4777/31250)⟩, ⟨27, true, (238451/1000000)⟩, ⟨26, true, (16467/125000)⟩, ⟨179, true, (124853/1000000)⟩, ⟨157, true, (46607/500000)⟩, ⟨169, true, (210223/1000000)⟩, ⟨469, true, (416861/1000000)⟩, ⟨146, true, (1801/8000)⟩, ⟨368, true, (122343/1000000)⟩, ⟨135, false, (217267/250000)⟩, ⟨134, false, (706671/1000000)⟩, ⟨489, true, (72431/200000)⟩, ⟨128, true, (360119/1000000)⟩, ⟨469, false, (304789/500000)⟩, ⟨379, true, (27289/200000)⟩, ⟨148, true, (250873/1000000)⟩, ⟨689, true, (251853/1000000)⟩, ⟨568, true, (54969/250000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 31, 32, 33, 34, 36, 37, 39, 41, 43, 47, 48, 49, 51, 53, 54, 55, 56, 58, 62, 63, 68, 69, 70, 71, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [76, 88, 18, 86, 80, 84, 50], ⟨268, true, (1611/15625)⟩⟩, ⟨.polynomial 111, [94, 31, 32, 89, 34, 79, 62], ⟨36, true, (24411/250000)⟩⟩, ⟨.polynomial 75, [17, 79, 45, 90, 87, 42, 60], ⟨346, true, (7617/50000)⟩⟩, ⟨.polynomial 112, [35, 73, 51, 9, 46, 74, 48], ⟨578, true, (30971/250000)⟩⟩, ⟨.polynomial 96, [84, 39, 47, 32, 21, 78, 61], ⟨178, true, (109109/500000)⟩⟩, ⟨.polynomial 78, [84, 94, 14, 45, 17, 54, 70], ⟨168, true, (119833/1000000)⟩⟩, ⟨.polynomial 79, [19, 0, 27, 46, 85, 38, 48], ⟨568, true, (223549/1000000)⟩⟩, ⟨.polynomial 80, [54, 84, 30, 45, 87, 44, 49], ⟨689, true, (64451/250000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (64451/250000)⟩, ⟨568, true, (223549/1000000)⟩, ⟨168, true, (119833/1000000)⟩, ⟨178, true, (109109/500000)⟩, ⟨578, true, (30971/250000)⟩, ⟨346, true, (7617/50000)⟩, ⟨36, true, (24411/250000)⟩, ⟨268, true, (1611/15625)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [100, 43, 17, 54, 20, 78, 49], ⟨79, true, (65149/500000)⟩⟩, ⟨.polynomial 107, [34, 78, 53, 82, 24, 44, 68], ⟨148, true, (255371/1000000)⟩⟩, ⟨.polynomial 36, [89, 79, 33, 80, 28, 45, 62], ⟨379, true, (137099/1000000)⟩⟩, ⟨.polynomial 37, [45, 12, 97], ⟨24, true, (12197/31250)⟩⟩, ⟨.polynomial 97, [10, 101, 52], ⟨38, true, (312987/1000000)⟩⟩, ⟨.polynomial 81, [11, 13, 90], ⟨39, true, (201779/500000)⟩⟩, ⟨.polynomial 39, [19, 105, 20], ⟨45, true, (346893/1000000)⟩⟩, ⟨.polynomial 40, [20, 6, 88], ⟨49, true, (367523/1000000)⟩⟩]
def state57 : List Endpoint := [⟨49, true, (367523/1000000)⟩, ⟨45, true, (346893/1000000)⟩, ⟨39, true, (201779/500000)⟩, ⟨38, true, (312987/1000000)⟩, ⟨24, true, (12197/31250)⟩, ⟨379, true, (137099/1000000)⟩, ⟨148, true, (255371/1000000)⟩, ⟨79, true, (65149/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 82, [104, 23, 93], ⟨239, true, (359357/1000000)⟩⟩, ⟨.polynomial 42, [103, 101, 31], ⟨245, true, (373767/1000000)⟩⟩, ⟨.polynomial 108, [104, 26, 57], ⟨124, true, (460137/1000000)⟩⟩, ⟨.polynomial 109, [105, 81, 26], ⟨469, false, (151613/250000)⟩⟩, ⟨.polynomial 98, [28, 19, 14], ⟨128, true, (364949/1000000)⟩⟩, ⟨.polynomial 85, [18, 99, 60], ⟨134, true, (94093/200000)⟩⟩, ⟨.polynomial 86, [103, 11, 95], ⟨349, true, (117213/250000)⟩⟩, ⟨.polynomial 45, [26, 12, 93], ⟨359, true, (378647/1000000)⟩⟩]
def state58 : List Endpoint := [⟨359, true, (378647/1000000)⟩, ⟨349, true, (117213/250000)⟩, ⟨134, true, (94093/200000)⟩, ⟨128, true, (364949/1000000)⟩, ⟨469, false, (151613/250000)⟩, ⟨124, true, (460137/1000000)⟩, ⟨245, true, (373767/1000000)⟩, ⟨239, true, (359357/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 46, [102, 64, 18], ⟨138, true, (41897/125000)⟩⟩, ⟨.polynomial 87, [31, 99, 61], ⟨145, true, (147941/500000)⟩⟩, ⟨.polynomial 48, [28, 99, 95], ⟨489, true, (364211/1000000)⟩⟩, ⟨.polynomial 99, [46], ⟨123, true, (34073/250000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (352059/500000)⟩⟩, ⟨.polynomial 50, [7], ⟨145, false, (105907/200000)⟩⟩, ⟨.polynomial 51, [43], ⟨135, false, (216661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [99, 117, 32, 65, 18, 118, 111], ⟨368, true, (2453/20000)⟩⟩]
def state59 : List Endpoint := [⟨368, true, (2453/20000)⟩, ⟨135, false, (216661/250000)⟩, ⟨145, false, (105907/200000)⟩, ⟨134, false, (352059/500000)⟩, ⟨123, true, (34073/250000)⟩, ⟨489, true, (364211/1000000)⟩, ⟨145, true, (147941/500000)⟩, ⟨138, true, (41897/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 31, 121, 66, 43, 13, 22], ⟨146, true, (45747/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 32, 122, 67, 38, 57, 35], ⟨467, true, (189673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [100, 33, 123, 68, 18, 119, 7], ⟨469, true, (419163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [101, 34, 124, 69, 26, 39, 104], ⟨679, true, (112923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 52, 62, 34, 126, 58, 108], ⟨169, true, (21279/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [102, 40, 128, 66, 46, 116], ⟨157, true, (46669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [103, 41, 129, 67, 128, 60, 110], ⟨179, true, (125309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [103, 7, 128, 37, 70, 67, 34], ⟨167, true, (176317/1000000)⟩⟩]
def state60 : List Endpoint := [⟨167, true, (176317/1000000)⟩, ⟨179, true, (125309/1000000)⟩, ⟨157, true, (46669/500000)⟩, ⟨169, true, (21279/100000)⟩, ⟨679, true, (112923/1000000)⟩, ⟨469, true, (419163/1000000)⟩, ⟨467, true, (189673/1000000)⟩, ⟨146, true, (45747/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨167, true, (176317/1000000)⟩, ⟨179, true, (125309/1000000)⟩, ⟨157, true, (46669/500000)⟩, ⟨169, true, (21279/100000)⟩, ⟨679, true, (112923/1000000)⟩, ⟨469, true, (419163/1000000)⟩, ⟨467, true, (189673/1000000)⟩, ⟨146, true, (45747/200000)⟩, ⟨368, true, (2453/20000)⟩, ⟨135, false, (216661/250000)⟩, ⟨145, false, (105907/200000)⟩, ⟨134, false, (352059/500000)⟩, ⟨123, true, (34073/250000)⟩, ⟨489, true, (364211/1000000)⟩, ⟨138, true, (41897/125000)⟩, ⟨359, true, (378647/1000000)⟩, ⟨349, true, (117213/250000)⟩, ⟨128, true, (364949/1000000)⟩, ⟨469, false, (151613/250000)⟩, ⟨245, true, (373767/1000000)⟩, ⟨239, true, (359357/1000000)⟩, ⟨45, true, (346893/1000000)⟩, ⟨39, true, (201779/500000)⟩, ⟨38, true, (312987/1000000)⟩, ⟨24, true, (12197/31250)⟩, ⟨379, true, (137099/1000000)⟩, ⟨148, true, (255371/1000000)⟩, ⟨689, true, (64451/250000)⟩, ⟨568, true, (223549/1000000)⟩, ⟨168, true, (119833/1000000)⟩, ⟨178, true, (109109/500000)⟩, ⟨578, true, (30971/250000)⟩, ⟨346, true, (7617/50000)⟩, ⟨36, true, (24411/250000)⟩, ⟨268, true, (1611/15625)⟩, ⟨69, true, (106457/500000)⟩, ⟨478, true, (178211/1000000)⟩, ⟨357, true, (37137/250000)⟩, ⟨47, true, (5769/40000)⟩, ⟨457, true, (27417/250000)⟩, ⟨269, true, (173357/1000000)⟩, ⟨126, true, (35503/250000)⟩, ⟨18, true, (13629/100000)⟩, ⟨14, true, (77517/500000)⟩, ⟨345, true, (33339/250000)⟩, ⟨248, true, (773/5000)⟩, ⟨356, true, (7527/50000)⟩, ⟨156, true, (90123/250000)⟩, ⟨139, true, (396223/1000000)⟩, ⟨56, true, (344809/1000000)⟩, ⟨25, true, (424451/1000000)⟩, ⟨137, true, (78581/200000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨149, false, (286976171237/500000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51, 53, 55, 56, 60, 62, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 5, 40, 88, 95, 43, 92], ⟨16, true, (105321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [65, 6, 41, 89, 20, 78], ⟨456, true, (189409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 82, 34, 98, 26, 97], ⟨26, true, (132267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 50, 83, 49, 55, 13], ⟨456, false, (379729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 6, 55, 41, 100, 54, 99], ⟨27, true, (243267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 7, 56, 42, 57, 16], ⟨347, false, (27987/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 9, 85, 86, 88, 32, 19], ⟨468, true, (76891/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 8, 82, 83, 0, 36, 34], ⟨678, true, (149601/1000000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (149601/1000000)⟩, ⟨468, true, (76891/500000)⟩, ⟨347, false, (27987/62500)⟩, ⟨27, true, (243267/1000000)⟩, ⟨456, false, (379729/1000000)⟩, ⟨26, true, (132267/1000000)⟩, ⟨456, true, (189409/1000000)⟩, ⟨16, true, (105321/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [63, 79, 83, 44, 51, 50, 100], ⟨17, true, (26817/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [64, 80, 84, 45, 41, 17, 88], ⟨367, true, (21011/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 40, 41, 12, 59, 9, 101], ⟨67, true, (160473/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [64, 82, 83, 42, 105, 34, 33], ⟨37, true, (190539/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 83, 84, 43, 93, 26, 60], ⟨137, true, (394917/1000000)⟩⟩, ⟨.polynomial 0, [8, 106, 98], ⟨25, true, (429267/1000000)⟩⟩, ⟨.polynomial 55, [107, 3, 87], ⟨56, true, (346473/1000000)⟩⟩, ⟨.polynomial 88, [105, 99, 5], ⟨237, true, (58211/200000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (58211/200000)⟩, ⟨56, true, (346473/1000000)⟩, ⟨25, true, (429267/1000000)⟩, ⟨137, true, (394917/1000000)⟩, ⟨37, true, (190539/500000)⟩, ⟨67, true, (160473/1000000)⟩, ⟨367, true, (21011/200000)⟩, ⟨17, true, (26817/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 1, [104, 102, 14], ⟨245, true, (375409/1000000)⟩⟩, ⟨.polynomial 100, [105, 58, 24], ⟨124, true, (463747/1000000)⟩⟩, ⟨.polynomial 58, [106, 102, 24], ⟨247, true, (375673/1000000)⟩⟩, ⟨.polynomial 59, [103, 53, 11], ⟨278, true, (69141/200000)⟩⟩, ⟨.polynomial 62, [100, 28, 49], ⟨138, true, (335483/1000000)⟩⟩, ⟨.polynomial 63, [101, 100, 24], ⟨139, true, (39879/100000)⟩⟩, ⟨.polynomial 110, [61, 98, 24], ⟨145, true, (148003/500000)⟩⟩, ⟨.polynomial 64, [99, 98, 24], ⟨149, true, (311309/1000000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (311309/1000000)⟩, ⟨145, true, (148003/500000)⟩, ⟨139, true, (39879/100000)⟩, ⟨138, true, (335483/1000000)⟩, ⟨278, true, (69141/200000)⟩, ⟨247, true, (375673/1000000)⟩, ⟨124, true, (463747/1000000)⟩, ⟨245, true, (375409/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [26, 97, 24], ⟨156, true, (72531/200000)⟩⟩, ⟨.polynomial 66, [98, 97, 29], ⟨569, true, (298923/1000000)⟩⟩, ⟨.polynomial 6, [115, 113, 46, 71, 86], ⟨234, true, (86/625)⟩⟩, ⟨.polynomial 67, [71, 6, 109, 108, 38], ⟨358, true, (77601/500000)⟩⟩, ⟨.polynomial 91, [110, 6, 44, 7, 39], ⟨389, true, (13803/50000)⟩⟩, ⟨.polynomial 68, [110, 19, 66, 109, 87], ⟨356, true, (6033/40000)⟩⟩, ⟨.polynomial 69, [3, 108, 13, 112, 82], ⟨248, true, (77957/500000)⟩⟩, ⟨.polynomial 101, [14, 36, 119, 108, 95], ⟨456, true, (95099/500000)⟩⟩]
def state64 : List Endpoint := [⟨456, true, (95099/500000)⟩, ⟨248, true, (77957/500000)⟩, ⟨356, true, (6033/40000)⟩, ⟨389, true, (13803/50000)⟩, ⟨358, true, (77601/500000)⟩, ⟨234, true, (86/625)⟩, ⟨569, true, (298923/1000000)⟩, ⟨156, true, (72531/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨456, true, (95099/500000)⟩, ⟨248, true, (77957/500000)⟩, ⟨356, true, (6033/40000)⟩, ⟨389, true, (13803/50000)⟩, ⟨358, true, (77601/500000)⟩, ⟨234, true, (86/625)⟩, ⟨569, true, (298923/1000000)⟩, ⟨156, true, (72531/200000)⟩, ⟨149, true, (311309/1000000)⟩, ⟨145, true, (148003/500000)⟩, ⟨139, true, (39879/100000)⟩, ⟨138, true, (335483/1000000)⟩, ⟨278, true, (69141/200000)⟩, ⟨247, true, (375673/1000000)⟩, ⟨124, true, (463747/1000000)⟩, ⟨237, true, (58211/200000)⟩, ⟨56, true, (346473/1000000)⟩, ⟨25, true, (429267/1000000)⟩, ⟨137, true, (394917/1000000)⟩, ⟨37, true, (190539/500000)⟩, ⟨367, true, (21011/200000)⟩, ⟨17, true, (26817/250000)⟩, ⟨468, true, (76891/500000)⟩, ⟨347, false, (27987/62500)⟩, ⟨27, true, (243267/1000000)⟩, ⟨456, false, (379729/1000000)⟩, ⟨26, true, (132267/1000000)⟩, ⟨16, true, (105321/1000000)⟩, ⟨167, true, (176317/1000000)⟩, ⟨179, true, (125309/1000000)⟩, ⟨157, true, (46669/500000)⟩, ⟨169, true, (21279/100000)⟩, ⟨469, true, (419163/1000000)⟩, ⟨467, true, (189673/1000000)⟩, ⟨146, true, (45747/200000)⟩, ⟨368, true, (2453/20000)⟩, ⟨135, false, (216661/250000)⟩, ⟨134, false, (352059/500000)⟩, ⟨123, true, (34073/250000)⟩, ⟨489, true, (364211/1000000)⟩, ⟨359, true, (378647/1000000)⟩, ⟨128, true, (364949/1000000)⟩, ⟨469, false, (151613/250000)⟩, ⟨45, true, (346893/1000000)⟩, ⟨379, true, (137099/1000000)⟩, ⟨148, true, (255371/1000000)⟩, ⟨689, true, (64451/250000)⟩, ⟨568, true, (223549/1000000)⟩, ⟨178, true, (109109/500000)⟩, ⟨36, true, (24411/250000)⟩, ⟨69, true, (106457/500000)⟩, ⟨47, true, (5769/40000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 50, 53, 57, 58, 59, 60, 62, 65, 67, 70, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 102, [93, 77, 43, 4, 64], ⟨345, true, (3381/25000)⟩⟩, ⟨.polynomial 103, [95, 19, 22, 39, 63], ⟨13, true, (59911/500000)⟩⟩, ⟨.polynomial 16, [96, 10, 93, 16, 63], ⟨14, true, (19561/125000)⟩⟩, ⟨.polynomial 104, [97, 51, 24, 44, 65], ⟨18, true, (138711/1000000)⟩⟩, ⟨.polynomial 17, [2, 77, 95, 84, 60], ⟨15, true, (114087/1000000)⟩⟩, ⟨.polynomial 92, [92, 12, 90, 39, 30], ⟨126, true, (72419/500000)⟩⟩, ⟨.polynomial 71, [93, 12, 91, 38, 31], ⟨269, true, (175867/1000000)⟩⟩, ⟨.polynomial 72, [58, 91, 99, 20, 75], ⟨457, true, (111329/1000000)⟩⟩]
def state65 : List Endpoint := [⟨457, true, (111329/1000000)⟩, ⟨269, true, (175867/1000000)⟩, ⟨126, true, (72419/500000)⟩, ⟨15, true, (114087/1000000)⟩, ⟨18, true, (138711/1000000)⟩, ⟨14, true, (19561/125000)⟩, ⟨13, true, (59911/500000)⟩, ⟨345, true, (3381/25000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 93, [32, 83, 29, 21, 70], ⟨47, true, (146831/1000000)⟩⟩, ⟨.polynomial 105, [24, 83, 22, 53, 32], ⟨279, true, (87733/500000)⟩⟩, ⟨.polynomial 94, [25, 40, 94, 28, 72], ⟨357, true, (1491/10000)⟩⟩, ⟨.polynomial 18, [24, 81, 23, 85, 71], ⟨478, true, (179783/1000000)⟩⟩, ⟨.polynomial 23, [13, 62, 51, 38, 98, 102, 71], ⟨46, true, (83587/500000)⟩⟩, ⟨.polynomial 73, [86, 62, 23, 29, 53, 40, 49], ⟨69, true, (8637/40000)⟩⟩, ⟨.polynomial 74, [91, 103, 18, 101, 95, 99, 66], ⟨268, true, (51849/500000)⟩⟩, ⟨.polynomial 111, [109, 35, 36, 104, 39, 94, 77], ⟨36, true, (98873/1000000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (98873/1000000)⟩, ⟨268, true, (51849/500000)⟩, ⟨69, true, (8637/40000)⟩, ⟨46, true, (83587/500000)⟩, ⟨478, true, (179783/1000000)⟩, ⟨357, true, (1491/10000)⟩, ⟨279, true, (87733/500000)⟩, ⟨47, true, (146831/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 75, [17, 94, 55, 105, 102, 51, 75], ⟨346, true, (152943/1000000)⟩⟩, ⟨.polynomial 112, [39, 88, 63, 9, 56, 89, 59], ⟨578, true, (3169/25000)⟩⟩, ⟨.polynomial 96, [99, 47, 57, 36, 21, 93, 76], ⟨178, true, (220429/1000000)⟩⟩, ⟨.polynomial 113, [64, 39, 30, 52, 100, 47, 56], ⟨678, true, (1897/12500)⟩⟩, ⟨.polynomial 78, [100, 110, 15, 55, 18, 67, 86], ⟨168, true, (30167/250000)⟩⟩, ⟨.polynomial 79, [20, 0, 30, 56, 101, 43, 58], ⟨568, true, (22631/100000)⟩⟩, ⟨.polynomial 80, [67, 100, 33, 54, 103, 53, 59], ⟨689, true, (65387/250000)⟩⟩, ⟨.polynomial 34, [116, 52, 18, 67, 21, 94, 59], ⟨79, true, (32813/250000)⟩⟩]
def state67 : List Endpoint := [⟨79, true, (32813/250000)⟩, ⟨689, true, (65387/250000)⟩, ⟨568, true, (22631/100000)⟩, ⟨168, true, (30167/250000)⟩, ⟨678, true, (1897/12500)⟩, ⟨178, true, (220429/1000000)⟩, ⟨578, true, (3169/25000)⟩, ⟨346, true, (152943/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨79, true, (32813/250000)⟩, ⟨689, true, (65387/250000)⟩, ⟨568, true, (22631/100000)⟩, ⟨168, true, (30167/250000)⟩, ⟨678, true, (1897/12500)⟩, ⟨178, true, (220429/1000000)⟩, ⟨578, true, (3169/25000)⟩, ⟨346, true, (152943/1000000)⟩, ⟨36, true, (98873/1000000)⟩, ⟨268, true, (51849/500000)⟩, ⟨69, true, (8637/40000)⟩, ⟨46, true, (83587/500000)⟩, ⟨478, true, (179783/1000000)⟩, ⟨357, true, (1491/10000)⟩, ⟨279, true, (87733/500000)⟩, ⟨47, true, (146831/1000000)⟩, ⟨457, true, (111329/1000000)⟩, ⟨269, true, (175867/1000000)⟩, ⟨126, true, (72419/500000)⟩, ⟨15, true, (114087/1000000)⟩, ⟨18, true, (138711/1000000)⟩, ⟨14, true, (19561/125000)⟩, ⟨345, true, (3381/25000)⟩, ⟨456, true, (95099/500000)⟩, ⟨248, true, (77957/500000)⟩, ⟨356, true, (6033/40000)⟩, ⟨358, true, (77601/500000)⟩, ⟨234, true, (86/625)⟩, ⟨156, true, (72531/200000)⟩, ⟨139, true, (39879/100000)⟩, ⟨138, true, (335483/1000000)⟩, ⟨247, true, (375673/1000000)⟩, ⟨124, true, (463747/1000000)⟩, ⟨56, true, (346473/1000000)⟩, ⟨25, true, (429267/1000000)⟩, ⟨137, true, (394917/1000000)⟩, ⟨37, true, (190539/500000)⟩, ⟨17, true, (26817/250000)⟩, ⟨26, true, (132267/1000000)⟩, ⟨179, true, (125309/1000000)⟩, ⟨157, true, (46669/500000)⟩, ⟨146, true, (45747/200000)⟩, ⟨368, true, (2453/20000)⟩, ⟨128, true, (364949/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (238753251801/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 34, 35, 37, 38, 40, 41, 42, 43, 45, 50, 53, 54, 58, 59, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 107, [32, 62, 43, 66, 24, 39, 52], ⟨148, true, (51777/200000)⟩⟩, ⟨.polynomial 36, [73, 63, 31, 64, 27, 40, 47], ⟨379, true, (137621/1000000)⟩⟩, ⟨.polynomial 37, [40, 13, 81], ⟨24, true, (392441/1000000)⟩⟩, ⟨.polynomial 97, [11, 85, 45], ⟨38, true, (314523/1000000)⟩⟩, ⟨.polynomial 81, [12, 14, 74], ⟨39, true, (203899/500000)⟩⟩, ⟨.polynomial 39, [20, 89, 21], ⟨45, true, (8779/25000)⟩⟩, ⟨.polynomial 40, [21, 6, 72], ⟨49, true, (371083/1000000)⟩⟩, ⟨.polynomial 82, [88, 24, 77], ⟨239, true, (361867/1000000)⟩⟩]
def state68 : List Endpoint := [⟨239, true, (361867/1000000)⟩, ⟨49, true, (371083/1000000)⟩, ⟨45, true, (8779/25000)⟩, ⟨39, true, (203899/500000)⟩, ⟨38, true, (314523/1000000)⟩, ⟨24, true, (392441/1000000)⟩, ⟨379, true, (137621/1000000)⟩, ⟨148, true, (51777/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 42, [87, 85, 31], ⟨245, true, (188099/500000)⟩⟩, ⟨.polynomial 108, [88, 27, 50], ⟨124, true, (466573/1000000)⟩⟩, ⟨.polynomial 109, [89, 65, 27], ⟨469, false, (301971/500000)⟩⟩, ⟨.polynomial 98, [29, 20, 14], ⟨128, true, (92301/250000)⟩⟩, ⟨.polynomial 114, [87, 21, 16], ⟨278, true, (174229/500000)⟩⟩, ⟨.polynomial 85, [20, 84, 54], ⟨134, true, (237339/500000)⟩⟩, ⟨.polynomial 86, [88, 12, 80], ⟨349, true, (234687/500000)⟩⟩, ⟨.polynomial 45, [28, 13, 78], ⟨359, true, (379721/1000000)⟩⟩]
def state69 : List Endpoint := [⟨359, true, (379721/1000000)⟩, ⟨349, true, (234687/500000)⟩, ⟨134, true, (237339/500000)⟩, ⟨278, true, (174229/500000)⟩, ⟨128, true, (92301/250000)⟩, ⟨469, false, (301971/500000)⟩, ⟨124, true, (466573/1000000)⟩, ⟨245, true, (188099/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 46, [87, 58, 19], ⟨138, true, (168159/500000)⟩⟩, ⟨.polynomial 87, [33, 84, 57], ⟨145, true, (297667/1000000)⟩⟩, ⟨.polynomial 48, [30, 84, 80], ⟨489, true, (365783/1000000)⟩⟩, ⟨.polynomial 99, [46], ⟨123, true, (86/625)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (702333/1000000)⟩⟩, ⟨.polynomial 50, [7], ⟨145, false, (262661/500000)⟩⟩, ⟨.polynomial 51, [44], ⟨135, false, (21619/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 102, 34, 61, 19, 103, 96], ⟨368, true, (122857/1000000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (122857/1000000)⟩, ⟨135, false, (21619/25000)⟩, ⟨145, false, (262661/500000)⟩, ⟨134, false, (702333/1000000)⟩, ⟨123, true, (86/625)⟩, ⟨489, true, (365783/1000000)⟩, ⟨145, true, (297667/1000000)⟩, ⟨138, true, (168159/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 33, 106, 62, 45, 14, 23], ⟨146, true, (231587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 34, 107, 63, 40, 56, 37], ⟨467, true, (38453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 35, 108, 64, 19, 104, 7], ⟨469, true, (84169/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [86, 36, 109, 65, 27, 41, 89], ⟨679, true, (56809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 53, 61, 36, 111, 57, 93], ⟨169, true, (214387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 42, 113, 65, 48, 101], ⟨157, true, (23359/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 43, 114, 66, 113, 59, 95], ⟨179, true, (62791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [88, 7, 113, 39, 68, 66, 36], ⟨167, true, (88889/500000)⟩⟩]
def state71 : List Endpoint := [⟨167, true, (88889/500000)⟩, ⟨179, true, (62791/500000)⟩, ⟨157, true, (23359/250000)⟩, ⟨169, true, (214387/1000000)⟩, ⟨679, true, (56809/500000)⟩, ⟨469, true, (84169/200000)⟩, ⟨467, true, (38453/200000)⟩, ⟨146, true, (231587/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 5, 49, 111, 118, 53, 115], ⟨16, true, (1653/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [88, 6, 50, 112, 24, 101], ⟨456, true, (191301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 105, 41, 121, 31, 120], ⟨26, true, (2653/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 63, 106, 60, 79, 13], ⟨456, false, (7537/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 6, 71, 49, 123, 70, 122], ⟨27, true, (49313/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 7, 72, 50, 81, 16], ⟨347, false, (445451/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [86, 9, 108, 109, 111, 37, 19], ⟨468, true, (30899/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [86, 101, 105, 51, 60, 59, 122], ⟨17, true, (6737/62500)⟩⟩]
def state72 : List Endpoint := [⟨17, true, (6737/62500)⟩, ⟨468, true, (30899/200000)⟩, ⟨347, false, (445451/1000000)⟩, ⟨27, true, (49313/200000)⟩, ⟨456, false, (7537/20000)⟩, ⟨26, true, (2653/20000)⟩, ⟨456, true, (191301/1000000)⟩, ⟨16, true, (1653/15625)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨17, true, (6737/62500)⟩, ⟨468, true, (30899/200000)⟩, ⟨347, false, (445451/1000000)⟩, ⟨27, true, (49313/200000)⟩, ⟨456, false, (7537/20000)⟩, ⟨26, true, (2653/20000)⟩, ⟨456, true, (191301/1000000)⟩, ⟨16, true, (1653/15625)⟩, ⟨167, true, (88889/500000)⟩, ⟨179, true, (62791/500000)⟩, ⟨157, true, (23359/250000)⟩, ⟨169, true, (214387/1000000)⟩, ⟨679, true, (56809/500000)⟩, ⟨469, true, (84169/200000)⟩, ⟨467, true, (38453/200000)⟩, ⟨146, true, (231587/1000000)⟩, ⟨368, true, (122857/1000000)⟩, ⟨135, false, (21619/25000)⟩, ⟨134, false, (702333/1000000)⟩, ⟨123, true, (86/625)⟩, ⟨489, true, (365783/1000000)⟩, ⟨138, true, (168159/500000)⟩, ⟨359, true, (379721/1000000)⟩, ⟨349, true, (234687/500000)⟩, ⟨278, true, (174229/500000)⟩, ⟨128, true, (92301/250000)⟩, ⟨469, false, (301971/500000)⟩, ⟨239, true, (361867/1000000)⟩, ⟨45, true, (8779/25000)⟩, ⟨39, true, (203899/500000)⟩, ⟨38, true, (314523/1000000)⟩, ⟨379, true, (137621/1000000)⟩, ⟨148, true, (51777/200000)⟩, ⟨689, true, (65387/250000)⟩, ⟨568, true, (22631/100000)⟩, ⟨168, true, (30167/250000)⟩, ⟨178, true, (220429/1000000)⟩, ⟨578, true, (3169/25000)⟩, ⟨346, true, (152943/1000000)⟩, ⟨36, true, (98873/1000000)⟩, ⟨69, true, (8637/40000)⟩, ⟨478, true, (179783/1000000)⟩, ⟨357, true, (1491/10000)⟩, ⟨47, true, (146831/1000000)⟩, ⟨457, true, (111329/1000000)⟩, ⟨126, true, (72419/500000)⟩, ⟨345, true, (3381/25000)⟩, ⟨248, true, (77957/500000)⟩, ⟨139, true, (39879/100000)⟩, ⟨56, true, (346473/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 29, 32, 34, 35, 36, 38, 39, 41, 42, 43, 45, 46, 47, 48, 50, 52, 53, 55, 56, 58, 62, 64, 69, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [53, 68, 72, 41, 38, 16, 76], ⟨367, true, (21033/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 37, 38, 11, 50, 8, 88], ⟨67, true, (16169/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 70, 71, 39, 92, 32, 31], ⟨37, true, (76657/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [54, 71, 72, 40, 81, 24, 51], ⟨137, true, (49553/125000)⟩⟩, ⟨.polynomial 0, [7, 93, 85], ⟨25, true, (86513/200000)⟩⟩, ⟨.polynomial 55, [94, 3, 75], ⟨56, true, (34769/100000)⟩⟩, ⟨.polynomial 88, [92, 86, 5], ⟨237, true, (58233/200000)⟩⟩, ⟨.polynomial 1, [91, 89, 13], ⟨245, true, (377301/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (377301/1000000)⟩, ⟨237, true, (58233/200000)⟩, ⟨56, true, (34769/100000)⟩, ⟨25, true, (86513/200000)⟩, ⟨137, true, (49553/125000)⟩, ⟨37, true, (76657/200000)⟩, ⟨67, true, (16169/100000)⟩, ⟨367, true, (21033/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 100, [92, 53, 23], ⟨124, true, (18777/40000)⟩⟩, ⟨.polynomial 58, [93, 89, 23], ⟨247, true, (75653/200000)⟩⟩, ⟨.polynomial 62, [87, 26, 45], ⟨138, true, (13461/40000)⟩⟩, ⟨.polynomial 63, [88, 87, 22], ⟨139, true, (400387/1000000)⟩⟩, ⟨.polynomial 110, [56, 85, 22], ⟨145, true, (59553/200000)⟩⟩, ⟨.polynomial 64, [86, 85, 22], ⟨149, true, (155791/500000)⟩⟩, ⟨.polynomial 65, [24, 84, 22], ⟨156, true, (182107/500000)⟩⟩, ⟨.polynomial 66, [85, 84, 27], ⟨569, true, (149809/500000)⟩⟩]
def state74 : List Endpoint := [⟨569, true, (149809/500000)⟩, ⟨156, true, (182107/500000)⟩, ⟨149, true, (155791/500000)⟩, ⟨145, true, (59553/200000)⟩, ⟨139, true, (400387/1000000)⟩, ⟨138, true, (13461/40000)⟩, ⟨247, true, (75653/200000)⟩, ⟨124, true, (18777/40000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 6, [101, 99, 43, 63, 73], ⟨234, true, (138589/1000000)⟩⟩, ⟨.polynomial 67, [63, 6, 96, 95, 35], ⟨358, true, (156697/1000000)⟩⟩, ⟨.polynomial 91, [97, 6, 41, 7, 36], ⟨389, true, (277919/1000000)⟩⟩, ⟨.polynomial 68, [97, 18, 61, 96, 74], ⟨356, true, (151047/1000000)⟩⟩, ⟨.polynomial 69, [3, 95, 12, 99, 70], ⟨248, true, (15679/100000)⟩⟩, ⟨.polynomial 101, [13, 34, 105, 95, 82], ⟨456, true, (191833/1000000)⟩⟩, ⟨.polynomial 102, [112, 97, 50, 4, 84], ⟨345, true, (34149/250000)⟩⟩, ⟨.polynomial 103, [114, 19, 23, 42, 83], ⟨13, true, (30161/250000)⟩⟩]
def state75 : List Endpoint := [⟨13, true, (30161/250000)⟩, ⟨345, true, (34149/250000)⟩, ⟨456, true, (191833/1000000)⟩, ⟨248, true, (15679/100000)⟩, ⟨356, true, (151047/1000000)⟩, ⟨389, true, (277919/1000000)⟩, ⟨358, true, (156697/1000000)⟩, ⟨234, true, (138589/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 16, [115, 10, 112, 15, 83], ⟨14, true, (157689/1000000)⟩⟩, ⟨.polynomial 104, [116, 61, 25, 50, 85], ⟨18, true, (140707/1000000)⟩⟩, ⟨.polynomial 17, [2, 97, 114, 104, 80], ⟨15, true, (114203/1000000)⟩⟩, ⟨.polynomial 92, [111, 12, 109, 42, 31], ⟨126, true, (147033/1000000)⟩⟩, ⟨.polynomial 71, [112, 12, 110, 41, 32], ⟨269, true, (177797/1000000)⟩⟩, ⟨.polynomial 72, [72, 110, 118, 19, 95], ⟨457, true, (56221/500000)⟩⟩, ⟨.polynomial 93, [33, 103, 30, 20, 90], ⟨47, true, (148659/1000000)⟩⟩, ⟨.polynomial 105, [24, 103, 21, 62, 33], ⟨279, true, (44413/250000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (44413/250000)⟩, ⟨47, true, (148659/1000000)⟩, ⟨457, true, (56221/500000)⟩, ⟨269, true, (177797/1000000)⟩, ⟨126, true, (147033/1000000)⟩, ⟨15, true, (114203/1000000)⟩, ⟨18, true, (140707/1000000)⟩, ⟨14, true, (157689/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 94, [25, 42, 113, 28, 92], ⟨357, true, (74759/500000)⟩⟩, ⟨.polynomial 18, [23, 101, 57, 105, 91], ⟨478, true, (36223/200000)⟩⟩, ⟨.polynomial 23, [13, 74, 54, 39, 117, 121, 91], ⟨46, true, (168327/1000000)⟩⟩, ⟨.polynomial 73, [106, 74, 23, 29, 57, 42, 52], ⟨69, true, (54517/250000)⟩⟩, ⟨.polynomial 74, [111, 122, 18, 120, 115, 118, 86], ⟨268, true, (104153/1000000)⟩⟩, ⟨.polynomial 111, [128, 36, 37, 123, 40, 114, 97], ⟨36, true, (49863/500000)⟩⟩, ⟨.polynomial 75, [17, 114, 58, 124, 121, 54, 95], ⟨346, true, (153369/1000000)⟩⟩, ⟨.polynomial 112, [40, 108, 72, 9, 59, 109, 65], ⟨578, true, (128811/1000000)⟩⟩]
def state77 : List Endpoint := [⟨578, true, (128811/1000000)⟩, ⟨346, true, (153369/1000000)⟩, ⟨36, true, (49863/500000)⟩, ⟨268, true, (104153/1000000)⟩, ⟨69, true, (54517/250000)⟩, ⟨46, true, (168327/1000000)⟩, ⟨478, true, (36223/200000)⟩, ⟨357, true, (74759/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨578, true, (128811/1000000)⟩, ⟨346, true, (153369/1000000)⟩, ⟨36, true, (49863/500000)⟩, ⟨268, true, (104153/1000000)⟩, ⟨69, true, (54517/250000)⟩, ⟨46, true, (168327/1000000)⟩, ⟨478, true, (36223/200000)⟩, ⟨357, true, (74759/500000)⟩, ⟨279, true, (44413/250000)⟩, ⟨47, true, (148659/1000000)⟩, ⟨457, true, (56221/500000)⟩, ⟨269, true, (177797/1000000)⟩, ⟨126, true, (147033/1000000)⟩, ⟨15, true, (114203/1000000)⟩, ⟨18, true, (140707/1000000)⟩, ⟨14, true, (157689/1000000)⟩, ⟨13, true, (30161/250000)⟩, ⟨345, true, (34149/250000)⟩, ⟨456, true, (191833/1000000)⟩, ⟨248, true, (15679/100000)⟩, ⟨356, true, (151047/1000000)⟩, ⟨389, true, (277919/1000000)⟩, ⟨358, true, (156697/1000000)⟩, ⟨234, true, (138589/1000000)⟩, ⟨156, true, (182107/500000)⟩, ⟨145, true, (59553/200000)⟩, ⟨139, true, (400387/1000000)⟩, ⟨138, true, (13461/40000)⟩, ⟨247, true, (75653/200000)⟩, ⟨124, true, (18777/40000)⟩, ⟨56, true, (34769/100000)⟩, ⟨25, true, (86513/200000)⟩, ⟨137, true, (49553/125000)⟩, ⟨37, true, (76657/200000)⟩, ⟨367, true, (21033/200000)⟩, ⟨17, true, (6737/62500)⟩, ⟨468, true, (30899/200000)⟩, ⟨26, true, (2653/20000)⟩, ⟨167, true, (88889/500000)⟩, ⟨179, true, (62791/500000)⟩, ⟨157, true, (23359/250000)⟩, ⟨169, true, (214387/1000000)⟩, ⟨469, true, (84169/200000)⟩, ⟨467, true, (38453/200000)⟩, ⟨146, true, (231587/1000000)⟩, ⟨368, true, (122857/1000000)⟩, ⟨135, false, (21619/25000)⟩, ⟨134, false, (702333/1000000)⟩, ⟨489, true, (365783/1000000)⟩, ⟨128, true, (92301/250000)⟩, ⟨379, true, (137621/1000000)⟩, ⟨148, true, (51777/200000)⟩, ⟨568, true, (22631/100000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨349, false, (25682884089/31250000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 39, 40, 41, 45, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 65, 71, 72, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 96, [82, 39, 48, 32, 21, 76, 59], ⟨178, true, (13881/62500)⟩⟩, ⟨.polynomial 113, [52, 35, 28, 44, 83, 39, 48], ⟨678, true, (154429/1000000)⟩⟩, ⟨.polynomial 78, [83, 92, 15, 47, 18, 54, 69], ⟨168, true, (15163/125000)⟩⟩, ⟨.polynomial 79, [20, 0, 28, 48, 84, 39, 50], ⟨568, true, (228341/1000000)⟩⟩, ⟨.polynomial 80, [55, 83, 31, 46, 86, 45, 51], ⟨689, true, (264317/1000000)⟩⟩, ⟨.polynomial 34, [98, 44, 18, 55, 21, 77, 51], ⟨79, true, (131933/1000000)⟩⟩, ⟨.polynomial 107, [35, 77, 55, 81, 25, 45, 67], ⟨148, true, (26177/100000)⟩⟩, ⟨.polynomial 36, [88, 78, 34, 79, 29, 46, 62], ⟨379, true, (34503/250000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (34503/250000)⟩, ⟨148, true, (26177/100000)⟩, ⟨79, true, (131933/1000000)⟩, ⟨689, true, (264317/1000000)⟩, ⟨568, true, (228341/1000000)⟩, ⟨168, true, (15163/125000)⟩, ⟨678, true, (154429/1000000)⟩, ⟨178, true, (13881/62500)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 37, [45, 13, 95], ⟨24, true, (393977/1000000)⟩⟩, ⟨.polynomial 97, [11, 99, 54], ⟨38, true, (315583/1000000)⟩⟩, ⟨.polynomial 81, [12, 14, 89], ⟨39, true, (205397/500000)⟩⟩, ⟨.polynomial 39, [20, 103, 21], ⟨45, true, (354101/1000000)⟩⟩, ⟨.polynomial 40, [21, 6, 87], ⟨49, true, (46699/125000)⟩⟩, ⟨.polynomial 82, [102, 24, 92], ⟨239, true, (363797/1000000)⟩⟩, ⟨.polynomial 42, [101, 99, 32], ⟨245, true, (377833/1000000)⟩⟩, ⟨.polynomial 108, [102, 27, 59], ⟨124, true, (23581/50000)⟩⟩]
def state79 : List Endpoint := [⟨124, true, (23581/50000)⟩, ⟨245, true, (377833/1000000)⟩, ⟨239, true, (363797/1000000)⟩, ⟨49, true, (46699/125000)⟩, ⟨45, true, (354101/1000000)⟩, ⟨39, true, (205397/500000)⟩, ⟨38, true, (315583/1000000)⟩, ⟨24, true, (393977/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 109, [103, 80, 27], ⟨469, false, (150503/250000)⟩⟩, ⟨.polynomial 98, [29, 20, 14], ⟨128, true, (37249/100000)⟩⟩, ⟨.polynomial 114, [101, 21, 16], ⟨278, true, (175791/500000)⟩⟩, ⟨.polynomial 85, [20, 99, 63], ⟨134, true, (119489/250000)⟩⟩, ⟨.polynomial 45, [27, 12, 92], ⟨359, true, (38053/100000)⟩⟩, ⟨.polynomial 46, [101, 66, 18], ⟨138, true, (337161/1000000)⟩⟩, ⟨.polynomial 87, [32, 98, 62], ⟨145, true, (149439/500000)⟩⟩, ⟨.polynomial 48, [29, 98, 94], ⟨489, true, (73423/200000)⟩⟩]
def state80 : List Endpoint := [⟨489, true, (73423/200000)⟩, ⟨145, true, (149439/500000)⟩, ⟨138, true, (337161/1000000)⟩, ⟨359, true, (38053/100000)⟩, ⟨134, true, (119489/250000)⟩, ⟨278, true, (175791/500000)⟩, ⟨128, true, (37249/100000)⟩, ⟨469, false, (150503/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 99, [47], ⟨123, true, (138589/1000000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (350561/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨145, false, (130511/250000)⟩⟩, ⟨.polynomial 51, [44], ⟨135, false, (215851/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [98, 115, 33, 65, 18, 116, 110], ⟨368, true, (123/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [97, 32, 119, 66, 44, 13, 22], ⟨146, true, (233887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [98, 33, 120, 67, 39, 58, 36], ⟨467, true, (1553/8000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [99, 34, 121, 68, 18, 117, 7], ⟨469, true, (422179/1000000)⟩⟩]
def state81 : List Endpoint := [⟨469, true, (422179/1000000)⟩, ⟨467, true, (1553/8000)⟩, ⟨146, true, (233887/1000000)⟩, ⟨368, true, (123/1000)⟩, ⟨135, false, (215851/250000)⟩, ⟨145, false, (130511/250000)⟩, ⟨134, false, (350561/500000)⟩, ⟨123, true, (138589/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨469, true, (422179/1000000)⟩, ⟨467, true, (1553/8000)⟩, ⟨146, true, (233887/1000000)⟩, ⟨368, true, (123/1000)⟩, ⟨135, false, (215851/250000)⟩, ⟨145, false, (130511/250000)⟩, ⟨134, false, (350561/500000)⟩, ⟨123, true, (138589/1000000)⟩, ⟨489, true, (73423/200000)⟩, ⟨138, true, (337161/1000000)⟩, ⟨359, true, (38053/100000)⟩, ⟨278, true, (175791/500000)⟩, ⟨128, true, (37249/100000)⟩, ⟨469, false, (150503/250000)⟩, ⟨245, true, (377833/1000000)⟩, ⟨239, true, (363797/1000000)⟩, ⟨45, true, (354101/1000000)⟩, ⟨39, true, (205397/500000)⟩, ⟨38, true, (315583/1000000)⟩, ⟨24, true, (393977/1000000)⟩, ⟨379, true, (34503/250000)⟩, ⟨148, true, (26177/100000)⟩, ⟨79, true, (131933/1000000)⟩, ⟨689, true, (264317/1000000)⟩, ⟨568, true, (228341/1000000)⟩, ⟨168, true, (15163/125000)⟩, ⟨178, true, (13881/62500)⟩, ⟨578, true, (128811/1000000)⟩, ⟨346, true, (153369/1000000)⟩, ⟨36, true, (49863/500000)⟩, ⟨268, true, (104153/1000000)⟩, ⟨69, true, (54517/250000)⟩, ⟨478, true, (36223/200000)⟩, ⟨357, true, (74759/500000)⟩, ⟨279, true, (44413/250000)⟩, ⟨47, true, (148659/1000000)⟩, ⟨457, true, (56221/500000)⟩, ⟨269, true, (177797/1000000)⟩, ⟨126, true, (147033/1000000)⟩, ⟨15, true, (114203/1000000)⟩, ⟨18, true, (140707/1000000)⟩, ⟨14, true, (157689/1000000)⟩, ⟨345, true, (34149/250000)⟩, ⟨248, true, (15679/100000)⟩, ⟨356, true, (151047/1000000)⟩, ⟨156, true, (182107/500000)⟩, ⟨139, true, (400387/1000000)⟩, ⟨56, true, (34769/100000)⟩, ⟨25, true, (86513/200000)⟩, ⟨137, true, (49553/125000)⟩, ⟨37, true, (76657/200000)⟩, ⟨17, true, (6737/62500)⟩, ⟨26, true, (2653/20000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨137, false, (574989295443/1000000000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨38, false, (269039217187/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 56, 58, 62, 63, 64, 65, 67, 69, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 30, 89, 52, 22, 34, 70], ⟨679, true, (22827/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 45, 48, 30, 91, 47, 74], ⟨169, true, (215449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [68, 35, 93, 52, 41, 82], ⟨157, true, (93511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 36, 94, 53, 93, 49, 76], ⟨179, true, (15719/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 93, 33, 55, 53, 30], ⟨167, true, (178863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 5, 42, 91, 98, 46, 95], ⟨16, true, (106177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [69, 6, 43, 92, 20, 82], ⟨456, true, (192667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 86, 35, 101, 26, 100], ⟨26, true, (66461/500000)⟩⟩]
def state82 : List Endpoint := [⟨26, true, (66461/500000)⟩, ⟨456, true, (192667/1000000)⟩, ⟨16, true, (106177/1000000)⟩, ⟨167, true, (178863/1000000)⟩, ⟨179, true, (15719/125000)⟩, ⟨157, true, (93511/1000000)⟩, ⟨169, true, (215449/1000000)⟩, ⟨679, true, (22827/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 53, 87, 52, 61, 13], ⟨456, false, (374679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 6, 58, 42, 103, 57, 102], ⟨27, true, (62227/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 7, 59, 43, 63, 16], ⟨347, false, (443771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [68, 9, 89, 90, 92, 32, 19], ⟨468, true, (155087/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [68, 82, 86, 44, 53, 52, 102], ⟨17, true, (54113/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [69, 83, 87, 45, 41, 16, 91], ⟨367, true, (52621/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 40, 41, 11, 61, 8, 103], ⟨67, true, (10163/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [69, 85, 86, 42, 107, 33, 32], ⟨37, true, (76969/200000)⟩⟩]
def state83 : List Endpoint := [⟨37, true, (76969/200000)⟩, ⟨67, true, (10163/62500)⟩, ⟨367, true, (52621/500000)⟩, ⟨17, true, (54113/500000)⟩, ⟨468, true, (155087/1000000)⟩, ⟨347, false, (443771/1000000)⟩, ⟨27, true, (62227/250000)⟩, ⟨456, false, (374679/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 86, 87, 43, 96, 25, 62], ⟨137, true, (397481/1000000)⟩⟩, ⟨.polynomial 0, [7, 108, 100], ⟨25, true, (108727/250000)⟩⟩, ⟨.polynomial 55, [109, 3, 90], ⟨56, true, (5447/15625)⟩⟩, ⟨.polynomial 88, [107, 101, 5], ⟨237, true, (145621/500000)⟩⟩, ⟨.polynomial 1, [106, 104, 13], ⟨245, true, (378667/1000000)⟩⟩, ⟨.polynomial 100, [107, 59, 23], ⟨124, true, (1481/3125)⟩⟩, ⟨.polynomial 58, [108, 104, 23], ⟨247, true, (3041/8000)⟩⟩, ⟨.polynomial 62, [102, 26, 48], ⟨138, true, (42163/125000)⟩⟩]
def state84 : List Endpoint := [⟨138, true, (42163/125000)⟩, ⟨247, true, (3041/8000)⟩, ⟨124, true, (1481/3125)⟩, ⟨245, true, (378667/1000000)⟩, ⟨237, true, (145621/500000)⟩, ⟨56, true, (5447/15625)⟩, ⟨25, true, (108727/250000)⟩, ⟨137, true, (397481/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 63, [103, 102, 22], ⟨139, true, (401449/1000000)⟩⟩, ⟨.polynomial 110, [61, 100, 22], ⟨145, true, (298953/1000000)⟩⟩, ⟨.polynomial 64, [101, 100, 22], ⟨149, true, (38969/125000)⟩⟩, ⟨.polynomial 65, [24, 99, 22], ⟨156, true, (182687/500000)⟩⟩, ⟨.polynomial 66, [100, 99, 27], ⟨569, true, (60027/200000)⟩⟩, ⟨.polynomial 6, [116, 114, 44, 72, 88], ⟨234, true, (139299/1000000)⟩⟩, ⟨.polynomial 67, [72, 6, 111, 110, 36], ⟨358, true, (15777/100000)⟩⟩, ⟨.polynomial 68, [111, 17, 64, 110, 89], ⟨356, true, (18901/125000)⟩⟩]
def state85 : List Endpoint := [⟨356, true, (18901/125000)⟩, ⟨358, true, (15777/100000)⟩, ⟨234, true, (139299/1000000)⟩, ⟨569, true, (60027/200000)⟩, ⟨156, true, (182687/500000)⟩, ⟨149, true, (38969/125000)⟩, ⟨145, true, (298953/1000000)⟩, ⟨139, true, (401449/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨356, true, (18901/125000)⟩, ⟨358, true, (15777/100000)⟩, ⟨234, true, (139299/1000000)⟩, ⟨569, true, (60027/200000)⟩, ⟨156, true, (182687/500000)⟩, ⟨149, true, (38969/125000)⟩, ⟨145, true, (298953/1000000)⟩, ⟨139, true, (401449/1000000)⟩, ⟨138, true, (42163/125000)⟩, ⟨247, true, (3041/8000)⟩, ⟨124, true, (1481/3125)⟩, ⟨245, true, (378667/1000000)⟩, ⟨237, true, (145621/500000)⟩, ⟨56, true, (5447/15625)⟩, ⟨25, true, (108727/250000)⟩, ⟨137, true, (397481/1000000)⟩, ⟨37, true, (76969/200000)⟩, ⟨367, true, (52621/500000)⟩, ⟨17, true, (54113/500000)⟩, ⟨468, true, (155087/1000000)⟩, ⟨347, false, (443771/1000000)⟩, ⟨27, true, (62227/250000)⟩, ⟨456, false, (374679/1000000)⟩, ⟨26, true, (66461/500000)⟩, ⟨16, true, (106177/1000000)⟩, ⟨167, true, (178863/1000000)⟩, ⟨179, true, (15719/125000)⟩, ⟨157, true, (93511/1000000)⟩, ⟨169, true, (215449/1000000)⟩, ⟨469, true, (422179/1000000)⟩, ⟨467, true, (1553/8000)⟩, ⟨146, true, (233887/1000000)⟩, ⟨368, true, (123/1000)⟩, ⟨135, false, (215851/250000)⟩, ⟨134, false, (350561/500000)⟩, ⟨123, true, (138589/1000000)⟩, ⟨489, true, (73423/200000)⟩, ⟨359, true, (38053/100000)⟩, ⟨278, true, (175791/500000)⟩, ⟨128, true, (37249/100000)⟩, ⟨469, false, (150503/250000)⟩, ⟨45, true, (354101/1000000)⟩, ⟨379, true, (34503/250000)⟩, ⟨148, true, (26177/100000)⟩, ⟨689, true, (264317/1000000)⟩, ⟨568, true, (228341/1000000)⟩, ⟨178, true, (13881/62500)⟩, ⟨36, true, (49863/500000)⟩, ⟨69, true, (54517/250000)⟩, ⟨47, true, (148659/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨129, false, (14394104061/31250000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨58, false, (175067/200000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45, 48, 52, 53, 55, 56, 58, 61, 63, 67, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [2, 72, 11, 76, 50], ⟨248, true, (157421/1000000)⟩⟩, ⟨.polynomial 101, [12, 30, 82, 72, 60], ⟨456, true, (193071/1000000)⟩⟩, ⟨.polynomial 102, [89, 74, 43, 3, 62], ⟨345, true, (137557/1000000)⟩⟩, ⟨.polynomial 103, [91, 18, 21, 38, 61], ⟨13, true, (121263/1000000)⟩⟩, ⟨.polynomial 16, [92, 9, 89, 14, 61], ⟨14, true, (158631/1000000)⟩⟩, ⟨.polynomial 104, [93, 51, 23, 44, 63], ⟨18, true, (142273/1000000)⟩⟩, ⟨.polynomial 17, [2, 74, 91, 81, 60], ⟨15, true, (114289/1000000)⟩⟩, ⟨.polynomial 92, [88, 11, 86, 38, 29], ⟨126, true, (18593/125000)⟩⟩]
def state86 : List Endpoint := [⟨126, true, (18593/125000)⟩, ⟨15, true, (114289/1000000)⟩, ⟨18, true, (142273/1000000)⟩, ⟨14, true, (158631/1000000)⟩, ⟨13, true, (121263/1000000)⟩, ⟨345, true, (137557/1000000)⟩, ⟨456, true, (193071/1000000)⟩, ⟨248, true, (157421/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 71, [89, 11, 87, 37, 30], ⟨269, true, (179287/1000000)⟩⟩, ⟨.polynomial 72, [58, 87, 95, 18, 72], ⟨457, true, (7077/62500)⟩⟩, ⟨.polynomial 93, [31, 80, 28, 19, 68], ⟨47, true, (7501/50000)⟩⟩, ⟨.polynomial 105, [23, 80, 20, 53, 31], ⟨279, true, (179253/1000000)⟩⟩, ⟨.polynomial 94, [24, 39, 90, 27, 70], ⟨357, true, (29963/200000)⟩⟩, ⟨.polynomial 18, [22, 78, 51, 82, 69], ⟨478, true, (182357/1000000)⟩⟩, ⟨.polynomial 23, [13, 62, 50, 37, 94, 98, 69], ⟨46, true, (169187/1000000)⟩⟩, ⟨.polynomial 73, [83, 62, 22, 28, 52, 39, 48], ⟨69, true, (109813/500000)⟩⟩]
def state87 : List Endpoint := [⟨69, true, (109813/500000)⟩, ⟨46, true, (169187/1000000)⟩, ⟨478, true, (182357/1000000)⟩, ⟨357, true, (29963/200000)⟩, ⟨279, true, (179253/1000000)⟩, ⟨47, true, (7501/50000)⟩, ⟨457, true, (7077/62500)⟩, ⟨269, true, (179287/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 74, [88, 99, 17, 97, 92, 95, 66], ⟨268, true, (104479/1000000)⟩⟩, ⟨.polynomial 111, [105, 34, 35, 100, 38, 91, 75], ⟨36, true, (20069/200000)⟩⟩, ⟨.polynomial 75, [17, 91, 54, 101, 98, 50, 73], ⟨346, true, (38423/250000)⟩⟩, ⟨.polynomial 112, [38, 85, 63, 9, 55, 86, 59], ⟨578, true, (26077/200000)⟩⟩, ⟨.polynomial 113, [63, 37, 28, 50, 96, 45, 54], ⟨678, true, (15641/100000)⟩⟩, ⟨.polynomial 78, [96, 105, 14, 53, 17, 66, 82], ⟨168, true, (121777/1000000)⟩⟩, ⟨.polynomial 79, [19, 0, 28, 54, 97, 41, 56], ⟨568, true, (229849/1000000)⟩⟩, ⟨.polynomial 80, [66, 96, 31, 52, 99, 51, 57], ⟨689, true, (266407/1000000)⟩⟩]
def state88 : List Endpoint := [⟨689, true, (266407/1000000)⟩, ⟨568, true, (229849/1000000)⟩, ⟨168, true, (121777/1000000)⟩, ⟨678, true, (15641/100000)⟩, ⟨578, true, (26077/200000)⟩, ⟨346, true, (38423/250000)⟩, ⟨36, true, (20069/200000)⟩, ⟨268, true, (104479/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨689, true, (266407/1000000)⟩, ⟨568, true, (229849/1000000)⟩, ⟨168, true, (121777/1000000)⟩, ⟨678, true, (15641/100000)⟩, ⟨578, true, (26077/200000)⟩, ⟨346, true, (38423/250000)⟩, ⟨36, true, (20069/200000)⟩, ⟨268, true, (104479/1000000)⟩, ⟨69, true, (109813/500000)⟩, ⟨46, true, (169187/1000000)⟩, ⟨478, true, (182357/1000000)⟩, ⟨357, true, (29963/200000)⟩, ⟨279, true, (179253/1000000)⟩, ⟨47, true, (7501/50000)⟩, ⟨457, true, (7077/62500)⟩, ⟨269, true, (179287/1000000)⟩, ⟨126, true, (18593/125000)⟩, ⟨15, true, (114289/1000000)⟩, ⟨18, true, (142273/1000000)⟩, ⟨14, true, (158631/1000000)⟩, ⟨13, true, (121263/1000000)⟩, ⟨345, true, (137557/1000000)⟩, ⟨456, true, (193071/1000000)⟩, ⟨248, true, (157421/1000000)⟩, ⟨356, true, (18901/125000)⟩, ⟨358, true, (15777/100000)⟩, ⟨234, true, (139299/1000000)⟩, ⟨156, true, (182687/500000)⟩, ⟨139, true, (401449/1000000)⟩, ⟨138, true, (42163/125000)⟩, ⟨247, true, (3041/8000)⟩, ⟨124, true, (1481/3125)⟩, ⟨56, true, (5447/15625)⟩, ⟨25, true, (108727/250000)⟩, ⟨137, true, (397481/1000000)⟩, ⟨37, true, (76969/200000)⟩, ⟨26, true, (66461/500000)⟩, ⟨179, true, (15719/125000)⟩, ⟨157, true, (93511/1000000)⟩, ⟨469, true, (422179/1000000)⟩, ⟨146, true, (233887/1000000)⟩, ⟨368, true, (123/1000)⟩, ⟨135, false, (215851/250000)⟩, ⟨128, true, (37249/100000)⟩, ⟨379, true, (34503/250000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨249, false, (872809/1000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨28, false, (282170235923/500000000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 34, 37, 38, 39, 40, 47, 50, 51, 53, 55, 56, 57, 63, 66, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 34, [79, 37, 17, 44, 20, 59, 42], ⟨79, true, (132409/1000000)⟩⟩, ⟨.polynomial 107, [32, 59, 44, 63, 24, 38, 52], ⟨148, true, (263993/1000000)⟩⟩, ⟨.polynomial 36, [70, 60, 31, 61, 27, 39, 49], ⟨379, true, (34573/250000)⟩⟩, ⟨.polynomial 37, [39, 12, 76], ⟨24, true, (395109/1000000)⟩⟩, ⟨.polynomial 97, [10, 80, 45], ⟨38, true, (63269/200000)⟩⟩, ⟨.polynomial 81, [11, 13, 71], ⟨39, true, (412971/1000000)⟩⟩, ⟨.polynomial 40, [19, 5, 68], ⟨49, true, (375429/1000000)⟩⟩, ⟨.polynomial 82, [82, 22, 73], ⟨239, true, (365287/1000000)⟩⟩]
def state89 : List Endpoint := [⟨239, true, (365287/1000000)⟩, ⟨49, true, (375429/1000000)⟩, ⟨39, true, (412971/1000000)⟩, ⟨38, true, (63269/200000)⟩, ⟨24, true, (395109/1000000)⟩, ⟨379, true, (34573/250000)⟩, ⟨148, true, (263993/1000000)⟩, ⟨79, true, (132409/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 42, [81, 80, 30], ⟨245, true, (379071/1000000)⟩⟩, ⟨.polynomial 108, [82, 25, 49], ⟨124, true, (475631/1000000)⟩⟩, ⟨.polynomial 109, [83, 25, 49], ⟨249, true, (347233/500000)⟩⟩, ⟨.polynomial 109, [84, 64, 26], ⟨469, false, (300261/500000)⟩⟩, ⟨.polynomial 114, [82, 19, 15], ⟨278, true, (353889/1000000)⟩⟩, ⟨.polynomial 85, [18, 80, 53], ⟨134, true, (480579/1000000)⟩⟩, ⟨.polynomial 46, [81, 55, 16], ⟨138, true, (337777/1000000)⟩⟩, ⟨.polynomial 87, [29, 78, 53], ⟨145, true, (299743/1000000)⟩⟩]
def state90 : List Endpoint := [⟨145, true, (299743/1000000)⟩, ⟨138, true, (337777/1000000)⟩, ⟨134, true, (480579/1000000)⟩, ⟨278, true, (353889/1000000)⟩, ⟨469, false, (300261/500000)⟩, ⟨249, true, (347233/500000)⟩, ⟨124, true, (475631/1000000)⟩, ⟨245, true, (379071/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 48, [26, 78, 74], ⟨489, true, (368357/1000000)⟩⟩, ⟨.polynomial 99, [43], ⟨123, true, (139299/1000000)⟩⟩, ⟨.polynomial 50, [2], ⟨134, false, (700257/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨145, false, (519421/1000000)⟩⟩, ⟨.polynomial 51, [41], ⟨135, false, (862443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 94, 30, 57, 16, 95, 90], ⟨368, true, (123103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 29, 98, 58, 41, 12, 20], ⟨146, true, (235687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 30, 99, 59, 36, 53, 33], ⟨467, true, (48889/250000)⟩⟩]
def state91 : List Endpoint := [⟨467, true, (48889/250000)⟩, ⟨146, true, (235687/1000000)⟩, ⟨368, true, (123103/1000000)⟩, ⟨135, false, (862443/1000000)⟩, ⟨145, false, (519421/1000000)⟩, ⟨134, false, (700257/1000000)⟩, ⟨123, true, (139299/1000000)⟩, ⟨489, true, (368357/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 31, 100, 60, 17, 13, 7], ⟨469, true, (423407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [80, 32, 101, 61, 24, 37, 83], ⟨679, true, (114509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 50, 58, 32, 103, 54, 87], ⟨169, true, (216197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 38, 105, 62, 44, 95], ⟨157, true, (23391/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 39, 106, 63, 105, 56, 89], ⟨179, true, (62933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [82, 4, 44, 102, 20, 93], ⟨456, true, (193799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 7, 97, 35, 111, 26, 110], ⟨26, true, (66561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 58, 98, 55, 76, 11], ⟨456, false, (74599/200000)⟩⟩]
def state92 : List Endpoint := [⟨456, false, (74599/200000)⟩, ⟨26, true, (66561/500000)⟩, ⟨456, true, (193799/1000000)⟩, ⟨179, true, (62933/500000)⟩, ⟨157, true, (23391/250000)⟩, ⟨169, true, (216197/1000000)⟩, ⟨679, true, (114509/1000000)⟩, ⟨469, true, (423407/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨456, false, (74599/200000)⟩, ⟨26, true, (66561/500000)⟩, ⟨456, true, (193799/1000000)⟩, ⟨179, true, (62933/500000)⟩, ⟨157, true, (23391/250000)⟩, ⟨169, true, (216197/1000000)⟩, ⟨679, true, (114509/1000000)⟩, ⟨469, true, (423407/1000000)⟩, ⟨467, true, (48889/250000)⟩, ⟨368, true, (123103/1000000)⟩, ⟨135, false, (862443/1000000)⟩, ⟨134, false, (700257/1000000)⟩, ⟨123, true, (139299/1000000)⟩, ⟨489, true, (368357/1000000)⟩, ⟨138, true, (337777/1000000)⟩, ⟨278, true, (353889/1000000)⟩, ⟨469, false, (300261/500000)⟩, ⟨239, true, (365287/1000000)⟩, ⟨39, true, (412971/1000000)⟩, ⟨38, true, (63269/200000)⟩, ⟨379, true, (34573/250000)⟩, ⟨148, true, (263993/1000000)⟩, ⟨689, true, (266407/1000000)⟩, ⟨568, true, (229849/1000000)⟩, ⟨168, true, (121777/1000000)⟩, ⟨578, true, (26077/200000)⟩, ⟨346, true, (38423/250000)⟩, ⟨69, true, (109813/500000)⟩, ⟨478, true, (182357/1000000)⟩, ⟨357, true, (29963/200000)⟩, ⟨47, true, (7501/50000)⟩, ⟨269, true, (179287/1000000)⟩, ⟨18, true, (142273/1000000)⟩, ⟨14, true, (158631/1000000)⟩, ⟨345, true, (137557/1000000)⟩, ⟨248, true, (157421/1000000)⟩, ⟨139, true, (401449/1000000)⟩, ⟨25, true, (108727/250000)⟩, ⟨137, true, (397481/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨139, false, (82924559597/125000000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨27, false, (21715043211/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 40, 42, 43, 45, 47, 50, 51, 53, 55, 60, 65, 66, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 4, 38, 29, 72, 37, 71], ⟨27, true, (250577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [11, 5, 39, 30, 40, 12], ⟨347, false, (55323/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 7, 59, 60, 62, 23, 15], ⟨468, true, (38893/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [45, 53, 57, 31, 36, 35, 71], ⟨17, true, (21713/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 54, 58, 32, 30, 13, 61], ⟨367, true, (105299/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 55, 56, 30, 75, 24, 23], ⟨37, true, (385991/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 56, 57, 31, 65, 20, 42], ⟨137, true, (398243/1000000)⟩⟩, ⟨.polynomial 88, [73, 68, 2], ⟨237, true, (291299/1000000)⟩⟩]
def state93 : List Endpoint := [⟨237, true, (291299/1000000)⟩, ⟨137, true, (398243/1000000)⟩, ⟨37, true, (385991/1000000)⟩, ⟨367, true, (105299/1000000)⟩, ⟨17, true, (21713/200000)⟩, ⟨468, true, (38893/250000)⟩, ⟨347, false, (55323/125000)⟩, ⟨27, true, (250577/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 1, [72, 71, 10], ⟨245, true, (379799/1000000)⟩⟩, ⟨.polynomial 58, [73, 70, 17], ⟨247, true, (95389/250000)⟩⟩, ⟨.polynomial 115, [74, 41, 17], ⟨249, true, (347847/500000)⟩⟩, ⟨.polynomial 62, [69, 20, 35], ⟨138, true, (8447/25000)⟩⟩, ⟨.polynomial 63, [70, 69, 17], ⟨139, true, (402197/1000000)⟩⟩, ⟨.polynomial 64, [68, 67, 16], ⟨149, true, (155933/500000)⟩⟩, ⟨.polynomial 66, [66, 65, 20], ⟨569, true, (300509/1000000)⟩⟩, ⟨.polynomial 6, [80, 4, 32, 50, 59], ⟨234, true, (140011/1000000)⟩⟩]
def state94 : List Endpoint := [⟨234, true, (140011/1000000)⟩, ⟨569, true, (300509/1000000)⟩, ⟨149, true, (155933/500000)⟩, ⟨139, true, (402197/1000000)⟩, ⟨138, true, (8447/25000)⟩, ⟨249, true, (347847/500000)⟩, ⟨247, true, (95389/250000)⟩, ⟨245, true, (379799/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 67, [50, 4, 76, 75, 27], ⟨358, true, (158541/1000000)⟩⟩, ⟨.polynomial 69, [1, 73, 8, 77, 56], ⟨248, true, (157981/1000000)⟩⟩, ⟨.polynomial 103, [89, 11, 14, 30, 64], ⟨13, true, (60859/500000)⟩⟩, ⟨.polynomial 17, [0, 72, 87, 78, 62], ⟨15, true, (114353/1000000)⟩⟩, ⟨.polynomial 71, [84, 5, 83, 27, 20], ⟨269, true, (11281/62500)⟩⟩, ⟨.polynomial 72, [51, 83, 90, 11, 69], ⟨457, true, (11383/100000)⟩⟩, ⟨.polynomial 105, [14, 76, 12, 42, 20], ⟨279, true, (180433/1000000)⟩⟩, ⟨.polynomial 94, [15, 27, 85, 16, 69], ⟨357, true, (150029/1000000)⟩⟩]
def state95 : List Endpoint := [⟨357, true, (150029/1000000)⟩, ⟨279, true, (180433/1000000)⟩, ⟨457, true, (11383/100000)⟩, ⟨269, true, (11281/62500)⟩, ⟨15, true, (114353/1000000)⟩, ⟨13, true, (60859/500000)⟩, ⟨248, true, (157981/1000000)⟩, ⟨358, true, (158541/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨357, true, (150029/1000000)⟩, ⟨279, true, (180433/1000000)⟩, ⟨457, true, (11383/100000)⟩, ⟨269, true, (11281/62500)⟩, ⟨15, true, (114353/1000000)⟩, ⟨13, true, (60859/500000)⟩, ⟨248, true, (157981/1000000)⟩, ⟨358, true, (158541/1000000)⟩, ⟨149, true, (155933/500000)⟩, ⟨139, true, (402197/1000000)⟩, ⟨138, true, (8447/25000)⟩, ⟨249, true, (347847/500000)⟩, ⟨247, true, (95389/250000)⟩, ⟨37, true, (385991/1000000)⟩, ⟨367, true, (105299/1000000)⟩, ⟨17, true, (21713/200000)⟩, ⟨468, true, (38893/250000)⟩, ⟨27, true, (250577/1000000)⟩, ⟨26, true, (66561/500000)⟩, ⟨179, true, (62933/500000)⟩, ⟨169, true, (216197/1000000)⟩, ⟨469, true, (423407/1000000)⟩, ⟨368, true, (123103/1000000)⟩, ⟨134, false, (700257/1000000)⟩, ⟨489, true, (368357/1000000)⟩, ⟨278, true, (353889/1000000)⟩, ⟨469, false, (300261/500000)⟩, ⟨148, true, (263993/1000000)⟩, ⟨689, true, (266407/1000000)⟩, ⟨568, true, (229849/1000000)⟩, ⟨69, true, (109813/500000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨158, false, (837004847431/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨289, false, (872809/1000000)⟩, ⟨279, false, (373161/1000000)⟩, ⟨127, false, (214263714249/500000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 18, 19, 20, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 40, 45, 46, 47, 51, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 18, [12, 40, 25, 43, 36], ⟨478, true, (183289/1000000)⟩⟩, ⟨.polynomial 23, [7, 31, 25, 19, 12, 55, 36], ⟨46, true, (170063/1000000)⟩⟩, ⟨.polynomial 74, [46, 55, 9, 53, 50, 52, 33], ⟨268, true, (104713/1000000)⟩⟩, ⟨.polynomial 111, [60, 17, 18, 56, 20, 49, 40], ⟨36, true, (50397/500000)⟩⟩, ⟨.polynomial 75, [10, 49, 28, 57, 15, 26, 39], ⟨346, true, (38551/250000)⟩⟩, ⟨.polynomial 112, [21, 46, 33, 7, 29, 47, 31], ⟨578, true, (32909/250000)⟩⟩, ⟨.polynomial 78, [53, 60, 10, 28, 11, 35, 44], ⟨168, true, (122129/1000000)⟩⟩, ⟨.polynomial 80, [34, 52, 17, 28, 55, 27, 30], ⟨689, true, (26807/100000)⟩⟩]
def state96 : List Endpoint := [⟨689, true, (26807/100000)⟩, ⟨168, true, (122129/1000000)⟩, ⟨578, true, (32909/250000)⟩, ⟨346, true, (38551/250000)⟩, ⟨36, true, (50397/500000)⟩, ⟨268, true, (104713/1000000)⟩, ⟨46, true, (170063/1000000)⟩, ⟨478, true, (183289/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 36, [55, 48, 18, 49, 15, 27, 41], ⟨379, true, (138493/1000000)⟩⟩, ⟨.polynomial 116, [27, 63, 6], ⟨28, true, (66167/200000)⟩⟩, ⟨.polynomial 97, [6, 64, 32], ⟨38, true, (316897/1000000)⟩⟩, ⟨.polynomial 82, [64, 14, 56], ⟨239, true, (11453/31250)⟩⟩, ⟨.polynomial 109, [63, 15, 33], ⟨249, true, (696903/1000000)⟩⟩, ⟨.polynomial 44, [62, 14, 54], ⟨259, true, (366433/1000000)⟩⟩, ⟨.polynomial 84, [11, 17, 6], ⟨289, true, (553279/1000000)⟩⟩, ⟨.polynomial 46, [61, 37, 8], ⟨138, true, (42279/125000)⟩⟩]
def state97 : List Endpoint := [⟨138, true, (42279/125000)⟩, ⟨289, true, (553279/1000000)⟩, ⟨259, true, (366433/1000000)⟩, ⟨249, true, (696903/1000000)⟩, ⟨239, true, (11453/31250)⟩, ⟨38, true, (316897/1000000)⟩, ⟨28, true, (66167/200000)⟩, ⟨379, true, (138493/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨138, true, (42279/125000)⟩, ⟨289, true, (553279/1000000)⟩, ⟨259, true, (366433/1000000)⟩, ⟨249, true, (696903/1000000)⟩, ⟨239, true, (11453/31250)⟩, ⟨38, true, (316897/1000000)⟩, ⟨28, true, (66167/200000)⟩, ⟨379, true, (138493/1000000)⟩, ⟨578, true, (32909/250000)⟩, ⟨346, true, (38551/250000)⟩, ⟨46, true, (170063/1000000)⟩, ⟨478, true, (183289/1000000)⟩, ⟨357, true, (150029/1000000)⟩, ⟨279, true, (180433/1000000)⟩, ⟨269, true, (11281/62500)⟩, ⟨15, true, (114353/1000000)⟩, ⟨149, true, (155933/500000)⟩, ⟨139, true, (402197/1000000)⟩, ⟨37, true, (385991/1000000)⟩, ⟨26, true, (66561/500000)⟩, ⟨589, false, (685178477023/1000000000000)⟩, ⟨489, false, (686509418391/1000000000000)⟩, ⟨35, false, (872809/1000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 16, 17, 19, 20, 24, 25, 29, 34, 48, 50, 54, 55, 56, 57, 59, 61, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 48, [11, 26, 24], ⟨489, true, (369289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [24, 31, 11, 20, 6, 32, 30], ⟨368, true, (123177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [24, 14, 37, 20, 17, 30], ⟨157, true, (93603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [24, 27, 29, 14, 12, 1, 30], ⟨367, true, (105379/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [24, 28, 29, 12, 32, 4, 21], ⟨137, true, (398809/1000000)⟩⟩]
def state98 : List Endpoint := [⟨137, true, (398809/1000000)⟩, ⟨367, true, (105379/1000000)⟩, ⟨157, true, (93603/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨489, true, (369289/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-66167/200000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-11453/31250),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-553279/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-696903/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-366433/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-369289/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-155933/500000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-398809/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93603/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-105379/1000000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-11281/62500),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-180433/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-138493/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (66167/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((66167/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (11453/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((11453/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (553279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((553279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (696903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((696903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (366433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((366433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨489, true, (369289/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((369289/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (155933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((155933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨137, true, (398809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((398809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (105379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((105379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (11281/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((11281/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (180433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((180433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (138493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((138493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := p.projected_budgets.2.t3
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
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((22951/125000),(272169/500000)), ((36373/250000),(100363/200000)), ((127427/250000),(866093/1000000)), ((217669/500000),(25713/31250)), ((101929/200000),(866093/1000000)), ((231043/500000),(25713/31250)), ((80927/250000),(340123/500000)), ((128307/1000000),(437657/1000000)), ((64729/200000),(7818/15625)), ((325583/500000),(80957/100000)), ((139369/200000),1), ((128307/1000000),(46107/100000)), ((36373/250000),(333957/1000000)), ((799279/1000000),1)]

def box0 : Box := [((148477/1000000),(57379/100000)), ((131473/1000000),(506313/1000000)), ((497969/1000000),(872809/1000000)), ((42621/100000),(427923/500000)), ((234277/500000),(872809/1000000)), ((53253/125000),(427923/500000)), ((294679/1000000),(693413/1000000)), ((24933/200000),(459029/1000000)), ((14779/50000),(7818/15625)), ((629041/1000000),(840579/1000000)), ((42797/62500),1), ((125449/1000000),(62437/125000)), ((131473/1000000),(190629/500000)), ((744377/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15591/125000)⟩, ⟨1,0,true,(148477/1000000)⟩, ⟨2,1,true,(131473/1000000)⟩, ⟨3,12,true,(131473/1000000)⟩, ⟨4,11,true,(125449/1000000)⟩, ⟨5,1,false,(506313/1000000)⟩, ⟨5,2,true,(497969/1000000)⟩, ⟨6,10,true,(42797/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((148477/1000000),(57379/100000)), ((131473/1000000),(506313/1000000)), ((497969/1000000),(27271/31250)), ((42621/100000),(427923/500000)), ((495277/1000000),(872809/1000000)), ((53253/125000),(849527/1000000)), ((294679/1000000),(693413/1000000)), ((3921/31250),(459029/1000000)), ((14779/50000),(7818/15625)), ((319379/500000),(165709/200000)), ((42797/62500),1), ((125449/1000000),(24149/50000)), ((131473/1000000),(190629/500000)), ((380907/500000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(380907/500000)⟩, ⟨8,4,true,(495277/1000000)⟩, ⟨9,2,false,(27271/31250)⟩, ⟨10,11,false,(24149/50000)⟩, ⟨11,5,false,(849527/1000000)⟩, ⟨12,7,true,(3921/31250)⟩, ⟨13,9,true,(319379/500000)⟩, ⟨14,9,false,(165709/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((148477/1000000),(57379/100000)), ((131473/1000000),(506313/1000000)), ((497969/1000000),(27271/31250)), ((42621/100000),(849527/1000000)), ((495277/1000000),(872809/1000000)), ((42621/100000),(849527/1000000)), ((311969/1000000),(43069/62500)), ((3921/31250),(452461/1000000)), ((155953/500000),(7818/15625)), ((319379/500000),(102619/125000)), ((42797/62500),1), ((125449/1000000),(24149/50000)), ((131473/1000000),(14339/40000)), ((380907/500000),1)]
def cutGroup2 : List Cut := [⟨15,6,false,(43069/62500)⟩, ⟨16,6,true,(311969/1000000)⟩, ⟨17,8,true,(155953/500000)⟩, ⟨18,9,false,(102619/125000)⟩, ⟨19,7,false,(452461/1000000)⟩, ⟨20,12,false,(14339/40000)⟩, ⟨21,3,false,(849527/1000000)⟩, ⟨21,5,true,(42621/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((148477/1000000),(286589/500000)), ((66329/500000),(506313/1000000)), ((497969/1000000),(871557/1000000)), ((13403/31250),(849527/1000000)), ((495277/1000000),(871557/1000000)), ((42621/100000),(849527/1000000)), ((311969/1000000),(43069/62500)), ((3921/31250),(452461/1000000)), ((155953/500000),(7818/15625)), ((319379/500000),(102619/125000)), ((42797/62500),1), ((3921/31250),(24149/50000)), ((66329/500000),(14339/40000)), ((380907/500000),1)]
def cutGroup3 : List Cut := [⟨22,4,false,(27271/31250)⟩, ⟨23,11,true,(3921/31250)⟩, ⟨24,2,false,(871557/1000000)⟩, ⟨25,4,false,(871557/1000000)⟩, ⟨26,12,true,(66329/500000)⟩, ⟨27,1,true,(66329/500000)⟩, ⟨28,3,true,(13403/31250)⟩, ⟨29,0,false,(286589/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((87399/500000),(286589/500000)), ((137833/1000000),(505061/1000000)), ((504329/1000000),(871557/1000000)), ((13403/31250),(849527/1000000)), ((495277/1000000),(871557/1000000)), ((43423/100000),(849527/1000000)), ((311969/1000000),(43069/62500)), ((3921/31250),(452461/1000000)), ((155953/500000),(7818/15625)), ((319379/500000),(102619/125000)), ((86389/125000),1), ((507/4000),(24149/50000)), ((137833/1000000),(14339/40000)), ((380907/500000),1)]
def cutGroup4 : List Cut := [⟨1,0,true,(87399/500000)⟩, ⟨2,1,true,(137833/1000000)⟩, ⟨3,5,true,(43423/100000)⟩, ⟨3,12,true,(137833/1000000)⟩, ⟨4,11,true,(507/4000)⟩, ⟨5,1,false,(505061/1000000)⟩, ⟨5,2,true,(504329/1000000)⟩, ⟨6,10,true,(86389/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((87399/500000),(286589/500000)), ((137833/1000000),(505061/1000000)), ((504329/1000000),(87133/100000)), ((13403/31250),(849527/1000000)), ((252019/500000),(871557/1000000)), ((43423/100000),(832993/1000000)), ((311969/1000000),(342837/500000)), ((126789/1000000),(452461/1000000)), ((155953/500000),(7818/15625)), ((642579/1000000),(102619/125000)), ((86389/125000),1), ((507/4000),(475111/1000000)), ((137833/1000000),(14339/40000)), ((388869/500000),1)]
def cutGroup5 : List Cut := [⟨7,13,true,(388869/500000)⟩, ⟨8,4,true,(252019/500000)⟩, ⟨9,2,false,(87133/100000)⟩, ⟨10,11,false,(475111/1000000)⟩, ⟨11,5,false,(832993/1000000)⟩, ⟨12,7,true,(126789/1000000)⟩, ⟨13,9,true,(642579/1000000)⟩, ⟨15,6,false,(342837/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((87399/500000),(286589/500000)), ((137833/1000000),(505061/1000000)), ((504329/1000000),(87133/100000)), ((13403/31250),(832993/1000000)), ((252019/500000),(87133/100000)), ((43423/100000),(832993/1000000)), ((318329/1000000),(342837/500000)), ((126789/1000000),(448961/1000000)), ((159133/500000),(7818/15625)), ((642579/1000000),(812369/1000000)), ((86389/125000),1), ((126789/1000000),(475111/1000000)), ((137833/1000000),(345687/1000000)), ((388869/500000),1)]
def cutGroup6 : List Cut := [⟨16,6,true,(318329/1000000)⟩, ⟨17,8,true,(159133/500000)⟩, ⟨18,9,false,(812369/1000000)⟩, ⟨19,7,false,(448961/1000000)⟩, ⟨20,12,false,(345687/1000000)⟩, ⟨21,3,false,(832993/1000000)⟩, ⟨22,4,false,(87133/100000)⟩, ⟨23,11,true,(126789/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((22951/125000),(140991/250000)), ((28259/200000),(505061/1000000)), ((504329/1000000),(868311/1000000)), ((43321/100000),(832993/1000000)), ((252019/500000),(868311/1000000)), ((443827/1000000),(832993/1000000)), ((318329/1000000),(342837/500000)), ((126789/1000000),(448961/1000000)), ((159133/500000),(7818/15625)), ((642579/1000000),(812369/1000000)), ((86389/125000),1), ((126789/1000000),(475111/1000000)), ((28259/200000),(345687/1000000)), ((388869/500000),1)]
def cutGroup7 : List Cut := [⟨24,2,false,(868311/1000000)⟩, ⟨25,4,false,(868311/1000000)⟩, ⟨26,0,false,(140991/250000)⟩, ⟨26,5,true,(443827/1000000)⟩, ⟨26,12,true,(28259/200000)⟩, ⟨27,1,true,(28259/200000)⟩, ⟨28,3,true,(43321/100000)⟩, ⟨1,0,true,(22951/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((22951/125000),(140991/250000)), ((35803/250000),(100363/200000)), ((127427/250000),(868311/1000000)), ((43321/100000),(832993/1000000)), ((252019/500000),(868311/1000000)), ((452637/1000000),(832993/1000000)), ((318329/1000000),(342837/500000)), ((126789/1000000),(448961/1000000)), ((159133/500000),(7818/15625)), ((642579/1000000),(812369/1000000)), ((696491/1000000),1), ((64129/500000),(475111/1000000)), ((35803/250000),(345687/1000000)), ((799279/1000000),1)]
def cutGroup8 : List Cut := [⟨2,1,true,(35803/250000)⟩, ⟨3,5,true,(452637/1000000)⟩, ⟨3,12,true,(35803/250000)⟩, ⟨4,11,true,(64129/500000)⟩, ⟨5,1,false,(100363/200000)⟩, ⟨5,2,true,(127427/250000)⟩, ⟨6,10,true,(696491/1000000)⟩, ⟨7,13,true,(799279/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((22951/125000),(140991/250000)), ((35803/250000),(100363/200000)), ((127427/250000),(217009/250000)), ((43321/100000),(832993/1000000)), ((101929/200000),(868311/1000000)), ((452637/1000000),(25713/31250)), ((318329/1000000),(340123/500000)), ((128307/1000000),(448961/1000000)), ((159133/500000),(7818/15625)), ((325583/500000),(812369/1000000)), ((139369/200000),1), ((64129/500000),(46107/100000)), ((35803/250000),(345687/1000000)), ((799279/1000000),1)]
def cutGroup9 : List Cut := [⟨8,4,true,(101929/200000)⟩, ⟨9,2,false,(217009/250000)⟩, ⟨9,10,true,(139369/200000)⟩, ⟨10,11,false,(46107/100000)⟩, ⟨11,5,false,(25713/31250)⟩, ⟨12,7,true,(128307/1000000)⟩, ⟨13,9,true,(325583/500000)⟩, ⟨15,6,false,(340123/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((22951/125000),(140991/250000)), ((35803/250000),(100363/200000)), ((127427/250000),(217009/250000)), ((43321/100000),(25713/31250)), ((101929/200000),(217009/250000)), ((452637/1000000),(25713/31250)), ((80927/250000),(340123/500000)), ((128307/1000000),(437657/1000000)), ((64729/200000),(7818/15625)), ((325583/500000),(80957/100000)), ((139369/200000),1), ((128307/1000000),(46107/100000)), ((35803/250000),(333957/1000000)), ((799279/1000000),1)]
def cutGroup10 : List Cut := [⟨16,6,true,(80927/250000)⟩, ⟨17,8,true,(64729/200000)⟩, ⟨18,9,false,(80957/100000)⟩, ⟨19,7,false,(437657/1000000)⟩, ⟨20,12,false,(333957/1000000)⟩, ⟨21,3,false,(25713/31250)⟩, ⟨22,4,false,(217009/250000)⟩, ⟨23,11,true,(128307/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,2,false,(866093/1000000)⟩, ⟨25,4,false,(866093/1000000)⟩, ⟨26,0,false,(272169/500000)⟩, ⟨26,5,true,(231043/500000)⟩, ⟨26,12,true,(36373/250000)⟩, ⟨27,1,true,(36373/250000)⟩, ⟨28,3,true,(217669/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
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
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  exact coordinate_bounds p hbox hs hstate98


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-115311679117/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((15873547/488281250))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-306398979/3125000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1267397869/12500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((9785550839/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33055258821/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((82162912107/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17706145083/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-127184618121/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-57194993231/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((23686886577/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4065677249/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((5457271583/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨157, false, (118659616109/500000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨145, false, (140270063891/250000000000)⟩, ⟨389, false, (8227763389/12500000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨124, false, (25713/31250)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720601/1000000)⟩, ⟨235, false, (720601/1000000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨45, false, (13761981283/20000000000)⟩, ⟨39, false, (6003035729/7812500000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨34, false, (392762923227/500000000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (108230778949/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨134, true, (109729936109/250000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (17706145083/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (22433172619/50000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (189769189001/1000000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (306398979/3125000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (164295393637/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7797919871/25000000000)⟩, ⟨29, true, (29072175067/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (7965609981/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (7551147449/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((7551147449/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (16375519861/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((16375519861/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (826997655447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((826997655447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (118659616109/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((118659616109/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (161794428023/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((161794428023/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (136711670459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((136711670459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (140270063891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((140270063891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (8227763389/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((8227763389/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (291047850831/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((291047850831/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (38762525269/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38762525269/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (133039778571/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((133039778571/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (866093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((866093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (771459719/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((771459719/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (85128051657/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((85128051657/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (213627/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((213627/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (17743/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((17743/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (106062542053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((106062542053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (2048852221/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((2048852221/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (213627/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((213627/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (25713/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((25713/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (720601/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((720601/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (720601/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((720601/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (42557177681/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((42557177681/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (864287808993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((864287808993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (43386759241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((43386759241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (19494182471/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((19494182471/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (13761981283/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((13761981283/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6003035729/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6003035729/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31368477141/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31368477141/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (866093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((866093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (392762923227/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((392762923227/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (33263948259/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((33263948259/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (202992875523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((202992875523/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (68408243757/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((68408243757/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,6) true (108230778949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-108230778949/1000000000000))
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
    floor_seed hs (3,4,7) true (12320832051/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-12320832051/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109729936109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109729936109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (133907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-133907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (17706145083/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17706145083/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (22433172619/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-22433172619/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (189769189001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-189769189001/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (306398979/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-306398979/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (164295393637/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-164295393637/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (7797919871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7797919871/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (29072175067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-29072175067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (7965609981/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-7965609981/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [[(1,[34, 378]), (-1,[37, 348]), (-1,[38, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 3 6 8
def clause : Clause := [[(-1,[36, 148]), (-1,[368, 14]), (-1,[68, 134]), (1,[38, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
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
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,2,7,8⟩
def clause : Clause := [[(-1,[12, 178]), (-1,[17, 128]), (1,[18, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 6 0 2 1 7
def clause : Clause := [[(-1,[12, 367]), (1,[127, 36]), (-1,[17, 236]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(1,[134, 678]), (-1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 6 8 0 2 1 7
def clause : Clause := [[(-1,[12, 678]), (-1,[127, 68]), (-1,[17, 268]), (1,[27, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(1,[346]), (-1,[369]), (-1,[349]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C141

namespace C142
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(1,[678]), (-1,[689]), (1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(1,[468]), (-1,[489]), (1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(1,[134, 167]), (-1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(1,[346, 167]), (-1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 1 6 3 4 7 8
def clause : Clause := [[(-1,[347, 168]), (-1,[478, 136]), (1,[378, 146]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (1,[146, 79]), (-1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(1,[78]), (-1,[89]), (1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.affine (2,4,8,9)
def clause : Clause := [[(1,[248]), (-1,[289]), (1,[249]), (-1,[489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C179

namespace C180
def rel : Relation := Relation.supportPent (1,6,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C180

namespace C181
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [[(-1,[36, 469]), (-1,[46, 369]), (1,[69, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (-1,[126, 468]), (1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (-1,[136, 468]), (1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(1,[346, 678]), (-1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (-1,[367, 168]), (1,[368, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [[(1,[48, 168]), (-1,[18, 468]), (-1,[68, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨9,0,5,1,6⟩
def clause : Clause := [[(1,[59, 169]), (-1,[19, 569]), (-1,[69, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨9,2,4,6,8⟩
def clause : Clause := [[(-1,[249, 689]), (-1,[269, 489]), (1,[289, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (-1,[279, 689]), (1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 0 5 4 6 8 9
def clause : Clause := [[(-1,[468, 59]), (-1,[689, 45]), (-1,[489, 56]), (1,[469, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(1,[467, 259]), (-1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 5 4 6 8 9
def clause : Clause := [[(-1,[468, 259]), (-1,[689, 245]), (-1,[489, 256]), (1,[469, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 5 6 1 7 8 9
def clause : Clause := [[(1,[178, 569]), (-1,[789, 156]), (-1,[189, 567]), (-1,[179, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 5 7 0 4 6 8
def clause : Clause := [[(1,[46, 578]), (-1,[468, 57]), (-1,[68, 457]), (-1,[48, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 1 6 2 4 8 9
def clause : Clause := [[(-1,[248, 169]), (-1,[489, 126]), (1,[289, 146]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C141.terms (by simpa [C141.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [104, 93, 72], ⟨25, true, (313449/1000000)⟩⟩, ⟨.polynomial 1, [100, 86, 55], ⟨39, true, (284047/1000000)⟩⟩, ⟨.polynomial 2, [79, 75, 53], ⟨245, true, (29423/100000)⟩⟩, ⟨.polynomial 3, [75, 73, 45], ⟨125, true, (363061/1000000)⟩⟩, ⟨.polynomial 4, [68, 57, 48], ⟨349, true, (13513/31250)⟩⟩, ⟨.polynomial 5, [112, 100, 111, 105, 39], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [106, 93, 0, 97, 34], ⟨15, true, (48417/500000)⟩⟩, ⟨.polynomial 7, [110, 81, 109, 82, 42], ⟨289, true, (149427/500000)⟩⟩]
def state0 : List Endpoint := [⟨289, true, (149427/500000)⟩, ⟨15, true, (48417/500000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (13513/31250)⟩, ⟨125, true, (363061/1000000)⟩, ⟨245, true, (29423/100000)⟩, ⟨39, true, (284047/1000000)⟩, ⟨25, true, (313449/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 82, 87, 83, 22], ⟨234, true, (13237/125000)⟩⟩, ⟨.polynomial 9, [86, 80, 83, 82, 29], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [110, 73, 107, 76, 41], ⟨358, true, (32431/250000)⟩⟩, ⟨.polynomial 11, [109, 74, 108, 75, 42], ⟨378, true, (15069/125000)⟩⟩, ⟨.polynomial 12, [109, 7, 10, 75, 43], ⟨389, true, (46803/250000)⟩⟩, ⟨.polynomial 13, [78, 67, 8, 73, 22], ⟨346, true, (65329/500000)⟩⟩, ⟨.polynomial 14, [76, 68, 75, 74, 23], ⟨356, true, (72951/500000)⟩⟩, ⟨.polynomial 15, [6, 58, 89, 78, 27], ⟨248, true, (119101/1000000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (119101/1000000)⟩, ⟨356, true, (72951/500000)⟩, ⟨346, true, (65329/500000)⟩, ⟨389, true, (46803/250000)⟩, ⟨378, true, (15069/125000)⟩, ⟨358, true, (32431/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (13237/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 59, 79, 62, 28], ⟨148, true, (187861/1000000)⟩⟩, ⟨.polynomial 17, [117, 89, 110, 99, 51], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 18, [118, 59, 11, 79, 29], ⟨59, true, (52857/500000)⟩⟩, ⟨.polynomial 19, [125, 65, 106, 97, 35], ⟨14, true, (159511/1000000)⟩⟩, ⟨.polynomial 20, [14, 61, 107, 82, 29], ⟨15, true, (29993/250000)⟩⟩, ⟨.polynomial 21, [97, 57, 88, 65, 36], ⟨478, true, (146237/1000000)⟩⟩, ⟨.polynomial 22, [94, 58, 89, 60, 37], ⟨578, true, (97491/1000000)⟩⟩, ⟨.polynomial 23, [120, 66, 106, 86, 30], ⟨48, true, (9067/62500)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (9067/62500)⟩, ⟨578, true, (97491/1000000)⟩, ⟨478, true, (146237/1000000)⟩, ⟨15, true, (29993/250000)⟩, ⟨14, true, (159511/1000000)⟩, ⟨59, true, (52857/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (187861/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [126, 70, 111, 98, 50], ⟨129, true, (62189/500000)⟩⟩, ⟨.polynomial 25, [99, 61, 17, 69, 29], ⟨279, true, (142673/1000000)⟩⟩, ⟨.polynomial 26, [14, 7, 62, 126, 13, 119, 50], ⟨379, true, (54783/500000)⟩⟩, ⟨.polynomial 27, [73, 132, 2, 123, 101, 117, 46], ⟨69, true, (1938/15625)⟩⟩, ⟨.polynomial 28, [12, 0, 71, 133, 102, 114, 42], ⟨46, true, (123183/1000000)⟩⟩, ⟨.polynomial 29, [26, 115, 102, 5, 106, 121, 61], ⟨456, true, (6709/50000)⟩⟩, ⟨.polynomial 30, [90, 102, 86, 26, 89, 103, 52], ⟨167, true, (47433/500000)⟩⟩, ⟨.polynomial 31, [91, 102, 85, 27, 88, 104, 53], ⟨169, true, (118871/1000000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (118871/1000000)⟩, ⟨167, true, (47433/500000)⟩, ⟨456, true, (6709/50000)⟩, ⟨46, true, (123183/1000000)⟩, ⟨69, true, (1938/15625)⟩, ⟨379, true, (54783/500000)⟩, ⟨279, true, (142673/1000000)⟩, ⟨129, true, (62189/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [122, 21, 118, 94, 120, 17, 62], ⟨168, true, (104117/1000000)⟩⟩, ⟨.polynomial 33, [127, 90, 72, 27, 14, 93, 44], ⟨69, true, (135397/1000000)⟩⟩, ⟨.polynomial 34, [111, 7, 103, 29, 110, 88, 55], ⟨467, true, (21191/200000)⟩⟩, ⟨.polynomial 35, [34, 82, 107, 15, 128, 113, 41], ⟨27, true, (3819/25000)⟩⟩, ⟨.polynomial 36, [135, 19, 91, 16, 122, 101, 65], ⟨146, true, (145697/1000000)⟩⟩, ⟨.polynomial 37, [131, 84, 77, 17, 130, 0, 43], ⟨67, true, (96833/1000000)⟩⟩, ⟨.polynomial 38, [138, 85, 17, 102, 32, 88, 49], ⟨47, true, (30011/250000)⟩⟩, ⟨.polynomial 39, [139, 85, 18, 34, 33, 87, 50], ⟨49, true, (294851/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (294851/1000000)⟩, ⟨47, true, (30011/250000)⟩, ⟨67, true, (96833/1000000)⟩, ⟨146, true, (145697/1000000)⟩, ⟨27, true, (3819/25000)⟩, ⟨467, true, (21191/200000)⟩, ⟨69, true, (135397/1000000)⟩, ⟨168, true, (104117/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨49, true, (294851/1000000)⟩, ⟨47, true, (30011/250000)⟩, ⟨67, true, (96833/1000000)⟩, ⟨27, true, (3819/25000)⟩, ⟨467, true, (21191/200000)⟩, ⟨69, true, (135397/1000000)⟩, ⟨168, true, (104117/1000000)⟩, ⟨169, true, (118871/1000000)⟩, ⟨167, true, (47433/500000)⟩, ⟨456, true, (6709/50000)⟩, ⟨46, true, (123183/1000000)⟩, ⟨279, true, (142673/1000000)⟩, ⟨129, true, (62189/500000)⟩, ⟨578, true, (97491/1000000)⟩, ⟨478, true, (146237/1000000)⟩, ⟨15, true, (29993/250000)⟩, ⟨14, true, (159511/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (119101/1000000)⟩, ⟨356, true, (72951/500000)⟩, ⟨346, true, (65329/500000)⟩, ⟨389, true, (46803/250000)⟩, ⟨378, true, (15069/125000)⟩, ⟨358, true, (32431/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨157, false, (118659616109/500000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨145, false, (140270063891/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨124, false, (25713/31250)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720601/1000000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨45, false, (13761981283/20000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨34, false, (392762923227/500000000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨134, true, (109729936109/250000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (22433172619/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7797919871/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 34, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 117, 118, 120, 121, 124, 126, 127, 129, 133, 137, 139, 140, 141, 143, 145, 146, 147] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 63, 59, 78, 21, 64, 28], ⟨379, true, (112653/1000000)⟩⟩, ⟨.polynomial 41, [105, 62, 13, 98, 96, 87, 30], ⟨29, true, (12163/100000)⟩⟩, ⟨.polynomial 42, [90, 96, 2, 86, 0, 68, 60], ⟨689, true, (18871/125000)⟩⟩, ⟨.polynomial 43, [93, 62, 70, 86, 15, 17, 46], ⟨178, true, (16121/100000)⟩⟩, ⟨.polynomial 44, [105, 63, 83, 97, 102, 69, 37], ⟨48, true, (43707/200000)⟩⟩, ⟨.polynomial 45, [105, 65, 20, 4, 30, 66, 41], ⟨79, true, (20303/200000)⟩⟩, ⟨.polynomial 46, [87, 65, 82, 71, 85, 66, 39], ⟨148, true, (259117/1000000)⟩⟩, ⟨.polynomial 47, [85, 66, 83, 68, 30, 67, 35], ⟨379, true, (62003/500000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (62003/500000)⟩, ⟨148, true, (259117/1000000)⟩, ⟨79, true, (20303/200000)⟩, ⟨48, true, (43707/200000)⟩, ⟨178, true, (16121/100000)⟩, ⟨689, true, (18871/125000)⟩, ⟨29, true, (12163/100000)⟩, ⟨379, true, (112653/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [111, 18, 97], ⟨24, true, (309183/1000000)⟩⟩, ⟨.polynomial 49, [12, 106, 95], ⟨25, true, (8469/25000)⟩⟩, ⟨.polynomial 50, [109, 12, 85], ⟨37, true, (282833/1000000)⟩⟩, ⟨.polynomial 51, [110, 16, 84], ⟨39, true, (321397/1000000)⟩⟩, ⟨.polynomial 52, [13, 109, 83], ⟨45, true, (76511/250000)⟩⟩, ⟨.polynomial 53, [14, 7, 78], ⟨49, true, (314559/1000000)⟩⟩, ⟨.polynomial 54, [111, 16, 76], ⟨56, true, (282833/1000000)⟩⟩, ⟨.polynomial 55, [107, 102, 34], ⟨235, true, (165951/500000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (165951/500000)⟩, ⟨56, true, (282833/1000000)⟩, ⟨49, true, (314559/1000000)⟩, ⟨45, true, (76511/250000)⟩, ⟨39, true, (321397/1000000)⟩, ⟨37, true, (282833/1000000)⟩, ⟨25, true, (8469/25000)⟩, ⟨24, true, (309183/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [105, 103, 25], ⟨245, true, (16009/50000)⟩⟩, ⟨.polynomial 57, [106, 102, 21], ⟨247, true, (58391/200000)⟩⟩, ⟨.polynomial 58, [104, 29, 79], ⟨259, true, (328673/1000000)⟩⟩, ⟨.polynomial 59, [99, 11, 84], ⟨349, true, (231711/500000)⟩⟩, ⟨.polynomial 60, [37, 12, 81], ⟨359, true, (348149/1000000)⟩⟩, ⟨.polynomial 61, [98, 96, 29], ⟨137, true, (140433/500000)⟩⟩, ⟨.polynomial 62, [99, 96, 28], ⟨138, true, (290117/1000000)⟩⟩, ⟨.polynomial 63, [100, 96, 30], ⟨139, true, (304871/1000000)⟩⟩]
def state7 : List Endpoint := [⟨139, true, (304871/1000000)⟩, ⟨138, true, (290117/1000000)⟩, ⟨137, true, (140433/500000)⟩, ⟨359, true, (348149/1000000)⟩, ⟨349, true, (231711/500000)⟩, ⟨259, true, (328673/1000000)⟩, ⟨247, true, (58391/200000)⟩, ⟨245, true, (16009/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [38, 89, 83], ⟨489, true, (332237/1000000)⟩⟩, ⟨.polynomial 65, [40], ⟨13, true, (29993/250000)⟩⟩, ⟨.polynomial 66, [98], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 67, [105], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [86, 117, 38, 131, 85, 79], ⟨56, false, (297969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 118, 39, 132, 127, 120, 108], ⟨368, true, (59143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [87, 116, 127, 33, 130, 14], ⟨357, true, (138273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 115, 125, 134, 18, 14, 101], ⟨456, true, (42481/250000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (42481/250000)⟩, ⟨357, true, (138273/1000000)⟩, ⟨368, true, (59143/500000)⟩, ⟨56, false, (297969/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (29993/250000)⟩, ⟨489, true, (332237/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 116, 126, 135, 33, 14, 46], ⟨467, true, (7733/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 117, 127, 136, 19, 121, 8], ⟨469, true, (383951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [89, 118, 128, 137, 28, 45, 93], ⟨679, true, (103167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 54, 20, 134, 130, 11, 98], ⟨169, true, (162189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 5, 133, 25, 51, 114], ⟨157, true, (46837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [89, 7, 131, 136, 53, 118, 30], ⟨146, true, (229741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [90, 8, 132, 137, 134, 16, 34], ⟨167, true, (2809/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [90, 110, 136, 40, 134, 106, 102], ⟨179, true, (59069/500000)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (59069/500000)⟩, ⟨167, true, (2809/20000)⟩, ⟨146, true, (229741/1000000)⟩, ⟨157, true, (46837/500000)⟩, ⟨169, true, (162189/1000000)⟩, ⟨679, true, (103167/1000000)⟩, ⟨469, true, (383951/1000000)⟩, ⟨467, true, (7733/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨179, true, (59069/500000)⟩, ⟨167, true, (2809/20000)⟩, ⟨146, true, (229741/1000000)⟩, ⟨157, true, (46837/500000)⟩, ⟨169, true, (162189/1000000)⟩, ⟨679, true, (103167/1000000)⟩, ⟨469, true, (383951/1000000)⟩, ⟨467, true, (7733/50000)⟩, ⟨456, true, (42481/250000)⟩, ⟨357, true, (138273/1000000)⟩, ⟨368, true, (59143/500000)⟩, ⟨56, false, (297969/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (29993/250000)⟩, ⟨489, true, (332237/1000000)⟩, ⟨139, true, (304871/1000000)⟩, ⟨138, true, (290117/1000000)⟩, ⟨359, true, (348149/1000000)⟩, ⟨349, true, (231711/500000)⟩, ⟨259, true, (328673/1000000)⟩, ⟨56, true, (282833/1000000)⟩, ⟨45, true, (76511/250000)⟩, ⟨39, true, (321397/1000000)⟩, ⟨25, true, (8469/25000)⟩, ⟨24, true, (309183/1000000)⟩, ⟨379, true, (62003/500000)⟩, ⟨148, true, (259117/1000000)⟩, ⟨48, true, (43707/200000)⟩, ⟨689, true, (18871/125000)⟩, ⟨29, true, (12163/100000)⟩, ⟨47, true, (30011/250000)⟩, ⟨67, true, (96833/1000000)⟩, ⟨168, true, (104117/1000000)⟩, ⟨46, true, (123183/1000000)⟩, ⟨129, true, (62189/500000)⟩, ⟨578, true, (97491/1000000)⟩, ⟨15, true, (29993/250000)⟩, ⟨14, true, (159511/1000000)⟩, ⟨248, true, (119101/1000000)⟩, ⟨346, true, (65329/500000)⟩, ⟨358, true, (32431/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨145, false, (140270063891/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨124, false, (25713/31250)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720601/1000000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨45, false, (13761981283/20000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨34, false, (392762923227/500000000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨134, true, (109729936109/250000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (22433172619/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 27, 28, 30, 31, 32, 33, 35, 37, 38, 41, 42, 46, 50, 52, 53, 55, 56, 58, 60, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 137, 138, 140, 142, 144, 145] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [11, 77, 32, 104, 105, 41, 10], ⟨378, true, (5809/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [63, 85, 43, 102, 93, 0, 76], ⟨678, true, (126509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 10, 98, 100, 110, 40, 39], ⟨16, true, (105599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 11, 99, 101, 100, 23], ⟨269, true, (68919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 6, 90, 44, 113, 29, 112], ⟨26, true, (30221/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 7, 91, 45, 17, 53], ⟨456, false, (407429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [59, 85, 32, 95, 20, 44, 109], ⟨17, true, (21323/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [58, 8, 92, 93, 20, 87], ⟨146, false, (56593/125000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (56593/125000)⟩, ⟨17, true, (21323/200000)⟩, ⟨456, false, (407429/1000000)⟩, ⟨26, true, (30221/250000)⟩, ⟨269, true, (68919/500000)⟩, ⟨16, true, (105599/1000000)⟩, ⟨678, true, (126509/1000000)⟩, ⟨378, true, (5809/40000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [58, 12, 92, 94, 98, 27], ⟨346, true, (135307/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [59, 13, 93, 95, 96, 27], ⟨356, true, (156271/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [60, 14, 94, 96, 98, 37, 25], ⟨468, true, (153783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 14, 91, 94, 45, 32, 8], ⟨67, true, (137911/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [56, 87, 88, 48, 36, 119, 42], ⟨27, true, (174801/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 88, 89, 49, 119, 118, 36], ⟨37, true, (43029/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 89, 90, 50, 101, 31, 30], ⟨137, true, (43707/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 90, 91, 51, 5, 25, 99], ⟨367, true, (105573/1000000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (105573/1000000)⟩, ⟨137, true, (43707/125000)⟩, ⟨37, true, (43029/125000)⟩, ⟨27, true, (174801/1000000)⟩, ⟨67, true, (137911/1000000)⟩, ⟨468, true, (153783/1000000)⟩, ⟨356, true, (156271/1000000)⟩, ⟨346, true, (135307/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [122, 84], ⟨58, true, (424091/1000000)⟩⟩, ⟨.polynomial 69, [12, 51, 115], ⟨24, true, (337067/1000000)⟩⟩, ⟨.polynomial 0, [5, 122, 113], ⟨25, true, (360801/1000000)⟩⟩, ⟨.polynomial 70, [123, 7, 96], ⟨56, true, (323911/1000000)⟩⟩, ⟨.polynomial 71, [121, 116, 10], ⟨235, true, (342271/1000000)⟩⟩, ⟨.polynomial 72, [122, 115, 5], ⟨237, true, (291573/1000000)⟩⟩, ⟨.polynomial 73, [123, 18, 106], ⟨239, true, (161919/500000)⟩⟩, ⟨.polynomial 2, [121, 119, 31], ⟨245, true, (88981/250000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (88981/250000)⟩, ⟨239, true, (161919/500000)⟩, ⟨237, true, (291573/1000000)⟩, ⟨235, true, (342271/1000000)⟩, ⟨56, true, (323911/1000000)⟩, ⟨25, true, (360801/1000000)⟩, ⟨24, true, (337067/1000000)⟩, ⟨58, true, (424091/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [122, 118, 31], ⟨247, true, (17033/50000)⟩⟩, ⟨.polynomial 75, [119, 118, 23], ⟨278, true, (312509/1000000)⟩⟩, ⟨.polynomial 76, [119, 22, 55], ⟨289, true, (190903/500000)⟩⟩, ⟨.polynomial 77, [18, 113, 29], ⟨134, true, (7157/15625)⟩⟩, ⟨.polynomial 78, [37, 54, 104], ⟨359, true, (355279/1000000)⟩⟩, ⟨.polynomial 79, [115, 39, 62], ⟨138, true, (315403/1000000)⟩⟩, ⟨.polynomial 80, [116, 114, 34], ⟨139, true, (348189/1000000)⟩⟩, ⟨.polynomial 81, [114, 111, 34], ⟨145, true, (139837/500000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (139837/500000)⟩, ⟨139, true, (348189/1000000)⟩, ⟨138, true, (315403/1000000)⟩, ⟨359, true, (355279/1000000)⟩, ⟨134, true, (7157/15625)⟩, ⟨289, true, (190903/500000)⟩, ⟨278, true, (312509/1000000)⟩, ⟨247, true, (17033/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨145, true, (139837/500000)⟩, ⟨139, true, (348189/1000000)⟩, ⟨138, true, (315403/1000000)⟩, ⟨359, true, (355279/1000000)⟩, ⟨134, true, (7157/15625)⟩, ⟨289, true, (190903/500000)⟩, ⟨278, true, (312509/1000000)⟩, ⟨247, true, (17033/50000)⟩, ⟨245, true, (88981/250000)⟩, ⟨239, true, (161919/500000)⟩, ⟨237, true, (291573/1000000)⟩, ⟨235, true, (342271/1000000)⟩, ⟨56, true, (323911/1000000)⟩, ⟨25, true, (360801/1000000)⟩, ⟨24, true, (337067/1000000)⟩, ⟨58, true, (424091/1000000)⟩, ⟨367, true, (105573/1000000)⟩, ⟨137, true, (43707/125000)⟩, ⟨37, true, (43029/125000)⟩, ⟨27, true, (174801/1000000)⟩, ⟨468, true, (153783/1000000)⟩, ⟨356, true, (156271/1000000)⟩, ⟨146, false, (56593/125000)⟩, ⟨17, true, (21323/200000)⟩, ⟨456, false, (407429/1000000)⟩, ⟨26, true, (30221/250000)⟩, ⟨16, true, (105599/1000000)⟩, ⟨179, true, (59069/500000)⟩, ⟨167, true, (2809/20000)⟩, ⟨146, true, (229741/1000000)⟩, ⟨157, true, (46837/500000)⟩, ⟨169, true, (162189/1000000)⟩, ⟨679, true, (103167/1000000)⟩, ⟨469, true, (383951/1000000)⟩, ⟨357, true, (138273/1000000)⟩, ⟨368, true, (59143/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (29993/250000)⟩, ⟨489, true, (332237/1000000)⟩, ⟨349, true, (231711/500000)⟩, ⟨45, true, (76511/250000)⟩, ⟨379, true, (62003/500000)⟩, ⟨148, true, (259117/1000000)⟩, ⟨48, true, (43707/200000)⟩, ⟨47, true, (30011/250000)⟩, ⟨46, true, (123183/1000000)⟩, ⟨129, true, (62189/500000)⟩, ⟨15, true, (29993/250000)⟩, ⟨248, true, (119101/1000000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨124, false, (25713/31250)⟩, ⟨245, false, (69/100)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨45, false, (13761981283/20000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨34, false, (392762923227/500000000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (22433172619/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 46, 47, 51, 54, 58, 59, 60, 63, 66, 67, 69, 71, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 123, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 140, 141] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 82, [85, 84, 27], ⟨149, true, (152069/500000)⟩⟩, ⟨.polynomial 83, [31, 83, 29], ⟨156, true, (81781/250000)⟩⟩, ⟨.polynomial 84, [84, 83, 34], ⟨569, true, (289167/1000000)⟩⟩, ⟨.polynomial 85, [17, 50, 109, 100, 69], ⟨29, true, (129391/1000000)⟩⟩, ⟨.polynomial 8, [104, 101, 13, 53, 65], ⟨234, true, (120667/1000000)⟩⟩, ⟨.polynomial 86, [110, 94, 43, 26, 63], ⟨36, true, (96167/1000000)⟩⟩, ⟨.polynomial 87, [99, 8, 97, 96, 43], ⟨358, true, (29619/200000)⟩⟩, ⟨.polynomial 88, [98, 8, 47, 9, 44], ⟨389, true, (61909/250000)⟩⟩]
def state14 : List Endpoint := [⟨389, true, (61909/250000)⟩, ⟨358, true, (29619/200000)⟩, ⟨36, true, (96167/1000000)⟩, ⟨234, true, (120667/1000000)⟩, ⟨29, true, (129391/1000000)⟩, ⟨569, true, (289167/1000000)⟩, ⟨156, true, (81781/250000)⟩, ⟨149, true, (152069/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 89, [98, 24, 42, 97, 65], ⟨356, true, (40461/250000)⟩⟩, ⟨.polynomial 90, [4, 96, 17, 100, 45], ⟨248, true, (72423/500000)⟩⟩, ⟨.polynomial 17, [115, 105, 114, 21, 88], ⟨357, true, (139671/1000000)⟩⟩, ⟨.polynomial 91, [59, 0, 115, 101, 85], ⟨157, true, (23467/250000)⟩⟩, ⟨.polynomial 19, [118, 11, 115, 111, 75], ⟨14, true, (165021/1000000)⟩⟩, ⟨.polynomial 20, [51, 96, 116, 103, 69], ⟨15, true, (15257/125000)⟩⟩, ⟨.polynomial 92, [112, 12, 110, 43, 38], ⟨126, true, (12711/100000)⟩⟩, ⟨.polynomial 93, [113, 12, 111, 48, 39], ⟨269, true, (76823/500000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (76823/500000)⟩, ⟨126, true, (12711/100000)⟩, ⟨15, true, (15257/125000)⟩, ⟨14, true, (165021/1000000)⟩, ⟨157, true, (23467/250000)⟩, ⟨357, true, (139671/1000000)⟩, ⟨248, true, (72423/500000)⟩, ⟨356, true, (40461/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 94, [61, 111, 120, 23, 93], ⟨457, true, (52767/500000)⟩⟩, ⟨.polynomial 95, [36, 102, 40, 24, 81], ⟨47, true, (25661/200000)⟩⟩, ⟨.polynomial 96, [28, 6, 113, 35, 82], ⟨357, true, (36537/250000)⟩⟩, ⟨.polynomial 21, [26, 99, 25, 103, 81], ⟨478, true, (171179/1000000)⟩⟩, ⟨.polynomial 24, [16, 19, 123, 117, 91], ⟨129, true, (66619/500000)⟩⟩, ⟨.polynomial 25, [118, 101, 26, 105, 74], ⟨279, true, (77297/500000)⟩⟩, ⟨.polynomial 27, [21, 47, 1, 68, 119, 48, 88], ⟨69, true, (4803/31250)⟩⟩, ⟨.polynomial 28, [13, 0, 62, 48, 120, 125, 84], ⟨46, true, (18573/125000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (18573/125000)⟩, ⟨69, true, (4803/31250)⟩, ⟨279, true, (77297/500000)⟩, ⟨129, true, (66619/500000)⟩, ⟨478, true, (171179/1000000)⟩, ⟨357, true, (36537/250000)⟩, ⟨47, true, (25661/200000)⟩, ⟨457, true, (52767/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 97, [107, 18, 25, 36, 27, 50, 82], ⟨69, true, (183863/1000000)⟩⟩, ⟨.polynomial 29, [33, 127, 121, 69, 123, 40, 101], ⟨456, true, (34897/200000)⟩⟩, ⟨.polynomial 98, [113, 127, 19, 124, 117, 122, 62], ⟨268, true, (50769/500000)⟩⟩, ⟨.polynomial 99, [17, 115, 66, 128, 124, 62, 88], ⟨346, true, (14799/100000)⟩⟩, ⟨.polynomial 100, [134, 61, 7, 4, 131, 126, 50], ⟨29, true, (141699/1000000)⟩⟩, ⟨.polynomial 101, [120, 56, 68, 46, 21, 114, 88], ⟨178, true, (95057/500000)⟩⟩, ⟨.polynomial 102, [123, 132, 71, 65, 135, 50, 105], ⟨568, true, (197803/1000000)⟩⟩, ⟨.polynomial 103, [121, 133, 17, 66, 69, 0, 105], ⟨168, true, (11859/100000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (11859/100000)⟩, ⟨568, true, (197803/1000000)⟩, ⟨178, true, (95057/500000)⟩, ⟨29, true, (141699/1000000)⟩, ⟨346, true, (14799/100000)⟩, ⟨268, true, (50769/500000)⟩, ⟨456, true, (34897/200000)⟩, ⟨69, true, (183863/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨168, true, (11859/100000)⟩, ⟨178, true, (95057/500000)⟩, ⟨29, true, (141699/1000000)⟩, ⟨346, true, (14799/100000)⟩, ⟨268, true, (50769/500000)⟩, ⟨456, true, (34897/200000)⟩, ⟨69, true, (183863/1000000)⟩, ⟨46, true, (18573/125000)⟩, ⟨279, true, (77297/500000)⟩, ⟨478, true, (171179/1000000)⟩, ⟨357, true, (36537/250000)⟩, ⟨47, true, (25661/200000)⟩, ⟨457, true, (52767/500000)⟩, ⟨269, true, (76823/500000)⟩, ⟨126, true, (12711/100000)⟩, ⟨15, true, (15257/125000)⟩, ⟨14, true, (165021/1000000)⟩, ⟨157, true, (23467/250000)⟩, ⟨248, true, (72423/500000)⟩, ⟨356, true, (40461/250000)⟩, ⟨358, true, (29619/200000)⟩, ⟨36, true, (96167/1000000)⟩, ⟨149, true, (152069/500000)⟩, ⟨145, true, (139837/500000)⟩, ⟨139, true, (348189/1000000)⟩, ⟨138, true, (315403/1000000)⟩, ⟨134, true, (7157/15625)⟩, ⟨247, true, (17033/50000)⟩, ⟨237, true, (291573/1000000)⟩, ⟨56, true, (323911/1000000)⟩, ⟨25, true, (360801/1000000)⟩, ⟨58, true, (424091/1000000)⟩, ⟨367, true, (105573/1000000)⟩, ⟨137, true, (43707/125000)⟩, ⟨37, true, (43029/125000)⟩, ⟨27, true, (174801/1000000)⟩, ⟨468, true, (153783/1000000)⟩, ⟨17, true, (21323/200000)⟩, ⟨26, true, (30221/250000)⟩, ⟨179, true, (59069/500000)⟩, ⟨146, true, (229741/1000000)⟩, ⟨169, true, (162189/1000000)⟩, ⟨469, true, (383951/1000000)⟩, ⟨368, true, (59143/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (29993/250000)⟩, ⟨379, true, (62003/500000)⟩, ⟨148, true, (259117/1000000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨245, false, (69/100)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨45, false, (13761981283/20000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 31, 32, 33, 34, 36, 39, 42, 44, 45, 47, 48, 49, 50, 51, 52, 55, 57, 59, 61, 63, 65, 67, 68, 69, 70, 74, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 104, [90, 0, 23, 43, 87, 36, 45], ⟨568, true, (215931/1000000)⟩⟩, ⟨.polynomial 105, [49, 86, 26, 43, 89, 42, 46], ⟨689, true, (222303/1000000)⟩⟩, ⟨.polynomial 45, [103, 41, 17, 49, 48, 80, 59], ⟨79, true, (62511/500000)⟩⟩, ⟨.polynomial 46, [29, 80, 28, 84, 91, 42, 57], ⟨148, true, (284893/1000000)⟩⟩, ⟨.polynomial 47, [91, 81, 29, 82, 24, 43, 55], ⟨379, true, (33667/250000)⟩⟩, ⟨.polynomial 48, [43, 12, 100], ⟨24, true, (90617/250000)⟩⟩, ⟨.polynomial 106, [27, 104, 49], ⟨38, true, (307453/1000000)⟩⟩, ⟨.polynomial 51, [28, 13, 92], ⟨39, true, (37303/100000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (37303/100000)⟩, ⟨38, true, (307453/1000000)⟩, ⟨24, true, (90617/250000)⟩, ⟨379, true, (33667/250000)⟩, ⟨148, true, (284893/1000000)⟩, ⟨79, true, (62511/500000)⟩, ⟨689, true, (222303/1000000)⟩, ⟨568, true, (215931/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [19, 108, 20], ⟨45, true, (326839/1000000)⟩⟩, ⟨.polynomial 53, [20, 6, 90], ⟨49, true, (346327/1000000)⟩⟩, ⟨.polynomial 107, [107, 23, 95], ⟨239, true, (169823/500000)⟩⟩, ⟨.polynomial 56, [106, 104, 16], ⟨245, true, (72097/200000)⟩⟩, ⟨.polynomial 108, [105, 16, 11], ⟨258, true, (410469/1000000)⟩⟩, ⟨.polynomial 109, [27, 17, 13], ⟨128, true, (173619/500000)⟩⟩, ⟨.polynomial 110, [18, 27, 12], ⟨289, true, (477487/1000000)⟩⟩, ⟨.polynomial 111, [18, 101, 55], ⟨134, true, (470731/1000000)⟩⟩]
def state19 : List Endpoint := [⟨134, true, (470731/1000000)⟩, ⟨289, true, (477487/1000000)⟩, ⟨128, true, (173619/500000)⟩, ⟨258, true, (410469/1000000)⟩, ⟨245, true, (72097/200000)⟩, ⟨239, true, (169823/500000)⟩, ⟨49, true, (346327/1000000)⟩, ⟨45, true, (326839/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [105, 11, 97], ⟨349, true, (118521/250000)⟩⟩, ⟨.polynomial 62, [103, 60, 17], ⟨138, true, (82469/250000)⟩⟩, ⟨.polynomial 112, [30, 100, 35], ⟨145, true, (146201/500000)⟩⟩, ⟨.polynomial 64, [28, 100, 96], ⟨489, true, (357179/1000000)⟩⟩, ⟨.polynomial 113, [48, 76], ⟨123, true, (69949/500000)⟩⟩, ⟨.polynomial 65, [36], ⟨13, true, (15257/125000)⟩⟩, ⟨.polynomial 66, [3], ⟨134, false, (353799/500000)⟩⟩, ⟨.polynomial 66, [7], ⟨145, false, (529269/1000000)⟩⟩]
def state20 : List Endpoint := [⟨145, false, (529269/1000000)⟩, ⟨134, false, (353799/500000)⟩, ⟨13, true, (15257/125000)⟩, ⟨123, true, (69949/500000)⟩, ⟨489, true, (357179/1000000)⟩, ⟨145, true, (146201/500000)⟩, ⟨138, true, (82469/250000)⟩, ⟨349, true, (118521/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [100, 119, 31, 62, 17, 120, 112], ⟨368, true, (61077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [100, 117, 125, 60, 56, 12], ⟨578, true, (28121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [99, 30, 124, 64, 17, 14, 110], ⟨456, true, (184351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [100, 31, 125, 65, 38, 54, 36], ⟨467, true, (175149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [101, 32, 126, 66, 18, 122, 8], ⟨469, true, (409543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [102, 33, 127, 67, 26, 37, 106], ⟨679, true, (6867/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [102, 49, 59, 51, 129, 54, 110], ⟨169, true, (94219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [103, 41, 131, 65, 46, 118], ⟨157, true, (95117/1000000)⟩⟩]
def state21 : List Endpoint := [⟨157, true, (95117/1000000)⟩, ⟨169, true, (94219/500000)⟩, ⟨679, true, (6867/62500)⟩, ⟨469, true, (409543/1000000)⟩, ⟨467, true, (175149/1000000)⟩, ⟨456, true, (184351/1000000)⟩, ⟨578, true, (28121/250000)⟩, ⟨368, true, (61077/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [103, 7, 130, 53, 48, 16, 28], ⟨146, true, (61159/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [104, 8, 131, 54, 70, 66, 34], ⟨167, true, (5239/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [104, 46, 134, 45, 133, 56, 114], ⟨179, true, (1899/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [100, 8, 128, 130, 137, 51, 50], ⟨16, true, (106623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 3, 122, 39, 139, 30, 138], ⟨26, true, (4013/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 4, 123, 40, 81, 13], ⟨456, false, (382517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [96, 119, 33, 127, 16, 54, 137], ⟨17, true, (54349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [96, 7, 72, 49, 142, 69, 141], ⟨27, true, (40223/200000)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (40223/200000)⟩, ⟨17, true, (54349/500000)⟩, ⟨456, false, (382517/1000000)⟩, ⟨26, true, (4013/31250)⟩, ⟨16, true, (106623/1000000)⟩, ⟨179, true, (1899/15625)⟩, ⟨167, true, (5239/31250)⟩, ⟨146, true, (61159/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨27, true, (40223/200000)⟩, ⟨17, true, (54349/500000)⟩, ⟨456, false, (382517/1000000)⟩, ⟨26, true, (4013/31250)⟩, ⟨16, true, (106623/1000000)⟩, ⟨179, true, (1899/15625)⟩, ⟨167, true, (5239/31250)⟩, ⟨146, true, (61159/250000)⟩, ⟨157, true, (95117/1000000)⟩, ⟨169, true, (94219/500000)⟩, ⟨679, true, (6867/62500)⟩, ⟨469, true, (409543/1000000)⟩, ⟨467, true, (175149/1000000)⟩, ⟨456, true, (184351/1000000)⟩, ⟨578, true, (28121/250000)⟩, ⟨368, true, (61077/500000)⟩, ⟨145, false, (529269/1000000)⟩, ⟨134, false, (353799/500000)⟩, ⟨13, true, (15257/125000)⟩, ⟨123, true, (69949/500000)⟩, ⟨489, true, (357179/1000000)⟩, ⟨138, true, (82469/250000)⟩, ⟨349, true, (118521/250000)⟩, ⟨289, true, (477487/1000000)⟩, ⟨128, true, (173619/500000)⟩, ⟨239, true, (169823/500000)⟩, ⟨49, true, (346327/1000000)⟩, ⟨39, true, (37303/100000)⟩, ⟨38, true, (307453/1000000)⟩, ⟨379, true, (33667/250000)⟩, ⟨148, true, (284893/1000000)⟩, ⟨689, true, (222303/1000000)⟩, ⟨568, true, (215931/1000000)⟩, ⟨168, true, (11859/100000)⟩, ⟨178, true, (95057/500000)⟩, ⟨29, true, (141699/1000000)⟩, ⟨346, true, (14799/100000)⟩, ⟨268, true, (50769/500000)⟩, ⟨69, true, (183863/1000000)⟩, ⟨46, true, (18573/125000)⟩, ⟨478, true, (171179/1000000)⟩, ⟨357, true, (36537/250000)⟩, ⟨47, true, (25661/200000)⟩, ⟨457, true, (52767/500000)⟩, ⟨126, true, (12711/100000)⟩, ⟨248, true, (72423/500000)⟩, ⟨139, true, (348189/1000000)⟩, ⟨56, true, (323911/1000000)⟩, ⟨367, true, (105573/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 29, 30, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 54, 58, 64, 69, 72, 84, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [57, 6, 48, 84, 85, 41], ⟨356, true, (8161/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [58, 7, 49, 85, 18, 81], ⟨146, false, (427309/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 11, 85, 86, 88, 32, 22], ⟨468, true, (40347/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 11, 83, 46, 42, 50, 7], ⟨67, true, (19043/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 9, 83, 84, 1, 37, 35], ⟨678, true, (145739/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [58, 80, 84, 45, 97, 28], ⟨279, true, (168343/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 81, 82, 20, 105, 34, 33], ⟨37, true, (93399/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 82, 83, 21, 92, 28, 53], ⟨137, true, (384719/1000000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (384719/1000000)⟩, ⟨37, true, (93399/250000)⟩, ⟨279, true, (168343/1000000)⟩, ⟨678, true, (145739/1000000)⟩, ⟨67, true, (19043/125000)⟩, ⟨468, true, (40347/250000)⟩, ⟨146, false, (427309/1000000)⟩, ⟨356, true, (8161/50000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 83, 84, 22, 7, 23, 91], ⟨367, true, (107109/1000000)⟩⟩, ⟨.polynomial 0, [9, 107, 99], ⟨25, true, (77423/200000)⟩⟩, ⟨.polynomial 70, [108, 6, 87], ⟨56, true, (42293/125000)⟩⟩, ⟨.polynomial 72, [106, 100, 2], ⟨237, true, (293109/1000000)⟩⟩, ⟨.polynomial 2, [105, 103, 25], ⟨245, true, (370351/1000000)⟩⟩, ⟨.polynomial 114, [106, 57, 20], ⟨124, true, (232373/500000)⟩⟩, ⟨.polynomial 74, [107, 103, 26], ⟨247, true, (361149/1000000)⟩⟩, ⟨.polynomial 75, [104, 52, 10], ⟨278, true, (340277/1000000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (340277/1000000)⟩, ⟨247, true, (361149/1000000)⟩, ⟨124, true, (232373/500000)⟩, ⟨245, true, (370351/1000000)⟩, ⟨237, true, (293109/1000000)⟩, ⟨56, true, (42293/125000)⟩, ⟨25, true, (77423/200000)⟩, ⟨367, true, (107109/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [52, 100, 23], ⟨134, true, (242813/500000)⟩⟩, ⟨.polynomial 79, [101, 32, 50], ⟨138, true, (20859/62500)⟩⟩, ⟨.polynomial 80, [102, 101, 27], ⟨139, true, (187219/500000)⟩⟩, ⟨.polynomial 81, [62, 99, 27], ⟨145, true, (293651/1000000)⟩⟩, ⟨.polynomial 82, [100, 99, 25], ⟨149, true, (19221/62500)⟩⟩, ⟨.polynomial 83, [29, 98, 27], ⟨156, true, (71153/200000)⟩⟩, ⟨.polynomial 84, [99, 98, 32], ⟨569, true, (4623/15625)⟩⟩, ⟨.polynomial 8, [117, 115, 48, 68, 84], ⟨234, true, (133103/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (133103/1000000)⟩, ⟨569, true, (4623/15625)⟩, ⟨156, true, (71153/200000)⟩, ⟨149, true, (19221/62500)⟩, ⟨145, true, (293651/1000000)⟩, ⟨139, true, (187219/500000)⟩, ⟨138, true, (20859/62500)⟩, ⟨134, true, (242813/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 86, [123, 108, 42, 23, 82], ⟨36, true, (48761/500000)⟩⟩, ⟨.polynomial 87, [113, 7, 111, 110, 42], ⟨358, true, (154371/1000000)⟩⟩, ⟨.polynomial 88, [112, 7, 48, 8, 43], ⟨389, true, (272817/1000000)⟩⟩, ⟨.polynomial 89, [112, 18, 68, 111, 84], ⟨356, true, (165223/1000000)⟩⟩, ⟨.polynomial 90, [4, 110, 15, 114, 77], ⟨248, true, (15301/100000)⟩⟩, ⟨.polynomial 115, [16, 40, 122, 110, 94], ⟨456, true, (187621/1000000)⟩⟩, ⟨.polynomial 116, [130, 22, 31, 49, 94], ⟨13, true, (15553/125000)⟩⟩, ⟨.polynomial 19, [131, 10, 128, 17, 94], ⟨14, true, (42323/250000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (42323/250000)⟩, ⟨13, true, (15553/125000)⟩, ⟨456, true, (187621/1000000)⟩, ⟨248, true, (15301/100000)⟩, ⟨356, true, (165223/1000000)⟩, ⟨389, true, (272817/1000000)⟩, ⟨358, true, (154371/1000000)⟩, ⟨36, true, (48761/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨14, true, (42323/250000)⟩, ⟨13, true, (15553/125000)⟩, ⟨456, true, (187621/1000000)⟩, ⟨248, true, (15301/100000)⟩, ⟨356, true, (165223/1000000)⟩, ⟨389, true, (272817/1000000)⟩, ⟨358, true, (154371/1000000)⟩, ⟨36, true, (48761/500000)⟩, ⟨569, true, (4623/15625)⟩, ⟨156, true, (71153/200000)⟩, ⟨149, true, (19221/62500)⟩, ⟨145, true, (293651/1000000)⟩, ⟨139, true, (187219/500000)⟩, ⟨138, true, (20859/62500)⟩, ⟨134, true, (242813/500000)⟩, ⟨278, true, (340277/1000000)⟩, ⟨247, true, (361149/1000000)⟩, ⟨237, true, (293109/1000000)⟩, ⟨56, true, (42293/125000)⟩, ⟨25, true, (77423/200000)⟩, ⟨367, true, (107109/1000000)⟩, ⟨137, true, (384719/1000000)⟩, ⟨37, true, (93399/250000)⟩, ⟨279, true, (168343/1000000)⟩, ⟨468, true, (40347/250000)⟩, ⟨146, false, (427309/1000000)⟩, ⟨27, true, (40223/200000)⟩, ⟨17, true, (54349/500000)⟩, ⟨456, false, (382517/1000000)⟩, ⟨26, true, (4013/31250)⟩, ⟨16, true, (106623/1000000)⟩, ⟨179, true, (1899/15625)⟩, ⟨146, true, (61159/250000)⟩, ⟨157, true, (95117/1000000)⟩, ⟨169, true, (94219/500000)⟩, ⟨469, true, (409543/1000000)⟩, ⟨368, true, (61077/500000)⟩, ⟨134, false, (353799/500000)⟩, ⟨489, true, (357179/1000000)⟩, ⟨128, true, (173619/500000)⟩, ⟨49, true, (346327/1000000)⟩, ⟨379, true, (33667/250000)⟩, ⟨148, true, (284893/1000000)⟩, ⟨568, true, (215931/1000000)⟩, ⟨178, true, (95057/500000)⟩, ⟨29, true, (141699/1000000)⟩, ⟨69, true, (183863/1000000)⟩, ⟨47, true, (25661/200000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 47, 49, 52, 56, 58, 61, 62, 64, 66, 67, 70, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 117, [99, 44, 27, 39, 63], ⟨18, true, (135257/1000000)⟩⟩, ⟨.polynomial 20, [2, 78, 97, 85, 56], ⟨15, true, (122723/1000000)⟩⟩, ⟨.polynomial 92, [94, 11, 92, 34, 30], ⟨126, true, (145973/1000000)⟩⟩, ⟨.polynomial 93, [95, 11, 93, 38, 31], ⟨269, true, (34301/200000)⟩⟩, ⟨.polynomial 94, [51, 93, 101, 20, 76], ⟨457, true, (2803/25000)⟩⟩, ⟨.polynomial 95, [31, 84, 32, 21, 68], ⟨47, true, (35361/250000)⟩⟩, ⟨.polynomial 96, [23, 39, 95, 27, 69], ⟨357, true, (155351/1000000)⟩⟩, ⟨.polynomial 21, [23, 81, 22, 85, 68], ⟨478, true, (91913/500000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (91913/500000)⟩, ⟨357, true, (155351/1000000)⟩, ⟨47, true, (35361/250000)⟩, ⟨457, true, (2803/25000)⟩, ⟨269, true, (34301/200000)⟩, ⟨126, true, (145973/1000000)⟩, ⟨15, true, (122723/1000000)⟩, ⟨18, true, (135257/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [53, 18, 104, 99, 76], ⟨129, true, (4333/31250)⟩⟩, ⟨.polynomial 28, [12, 55, 47, 38, 100, 104, 69], ⟨46, true, (162131/1000000)⟩⟩, ⟨.polynomial 98, [91, 104, 16, 102, 95, 100, 58], ⟨268, true, (51723/500000)⟩⟩, ⟨.polynomial 32, [41, 17, 106, 95, 10, 15, 81], ⟨168, true, (119327/1000000)⟩⟩, ⟨.polynomial 118, [2, 24, 47, 13, 52, 95, 49], ⟨69, true, (101663/500000)⟩⟩, ⟨.polynomial 99, [16, 95, 51, 107, 104, 49, 73], ⟨346, true, (30947/200000)⟩⟩, ⟨.polynomial 100, [113, 49, 5, 4, 110, 106, 39], ⟨29, true, (161983/1000000)⟩⟩, ⟨.polynomial 119, [3, 10, 39, 48, 57, 91, 40], ⟨578, true, (64619/500000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (64619/500000)⟩, ⟨29, true, (161983/1000000)⟩, ⟨346, true, (30947/200000)⟩, ⟨69, true, (101663/500000)⟩, ⟨168, true, (119327/1000000)⟩, ⟨268, true, (51723/500000)⟩, ⟨46, true, (162131/1000000)⟩, ⟨129, true, (4333/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 101, [101, 47, 54, 37, 21, 95, 74], ⟨178, true, (55093/250000)⟩⟩, ⟨.polynomial 103, [101, 112, 15, 53, 18, 60, 87], ⟨168, true, (2457/20000)⟩⟩, ⟨.polynomial 104, [105, 0, 29, 54, 102, 42, 55], ⟨568, true, (58057/250000)⟩⟩, ⟨.polynomial 105, [61, 101, 32, 54, 104, 53, 56], ⟨689, true, (127687/500000)⟩⟩, ⟨.polynomial 45, [118, 51, 18, 61, 21, 95, 77], ⟨79, true, (129829/1000000)⟩⟩, ⟨.polynomial 46, [35, 95, 34, 99, 106, 52, 75], ⟨148, true, (75163/250000)⟩⟩, ⟨.polynomial 47, [106, 96, 35, 97, 28, 53, 73], ⟨379, true, (138261/1000000)⟩⟩, ⟨.polynomial 48, [52, 13, 115], ⟨24, true, (383547/1000000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (383547/1000000)⟩, ⟨379, true, (138261/1000000)⟩, ⟨148, true, (75163/250000)⟩, ⟨79, true, (129829/1000000)⟩, ⟨689, true, (127687/500000)⟩, ⟨568, true, (58057/250000)⟩, ⟨168, true, (2457/20000)⟩, ⟨178, true, (55093/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨24, true, (383547/1000000)⟩, ⟨379, true, (138261/1000000)⟩, ⟨148, true, (75163/250000)⟩, ⟨79, true, (129829/1000000)⟩, ⟨689, true, (127687/500000)⟩, ⟨568, true, (58057/250000)⟩, ⟨168, true, (2457/20000)⟩, ⟨178, true, (55093/250000)⟩, ⟨578, true, (64619/500000)⟩, ⟨29, true, (161983/1000000)⟩, ⟨346, true, (30947/200000)⟩, ⟨69, true, (101663/500000)⟩, ⟨268, true, (51723/500000)⟩, ⟨46, true, (162131/1000000)⟩, ⟨478, true, (91913/500000)⟩, ⟨357, true, (155351/1000000)⟩, ⟨47, true, (35361/250000)⟩, ⟨457, true, (2803/25000)⟩, ⟨269, true, (34301/200000)⟩, ⟨126, true, (145973/1000000)⟩, ⟨15, true, (122723/1000000)⟩, ⟨14, true, (42323/250000)⟩, ⟨456, true, (187621/1000000)⟩, ⟨248, true, (15301/100000)⟩, ⟨356, true, (165223/1000000)⟩, ⟨36, true, (48761/500000)⟩, ⟨139, true, (187219/500000)⟩, ⟨247, true, (361149/1000000)⟩, ⟨56, true, (42293/125000)⟩, ⟨25, true, (77423/200000)⟩, ⟨367, true, (107109/1000000)⟩, ⟨137, true, (384719/1000000)⟩, ⟨37, true, (93399/250000)⟩, ⟨279, true, (168343/1000000)⟩, ⟨17, true, (54349/500000)⟩, ⟨26, true, (4013/31250)⟩, ⟨146, true, (61159/250000)⟩, ⟨157, true, (95117/1000000)⟩, ⟨368, true, (61077/500000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨149, false, (136711670459/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 31, 36, 40, 42, 43, 44, 45, 46, 47, 51, 53, 56, 57, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 106, [25, 86, 38], ⟨38, true, (78169/250000)⟩⟩, ⟨.polynomial 51, [26, 12, 74], ⟨39, true, (49231/125000)⟩⟩, ⟨.polynomial 52, [18, 90, 19], ⟨45, true, (86641/250000)⟩⟩, ⟨.polynomial 53, [19, 6, 72], ⟨49, true, (364273/1000000)⟩⟩, ⟨.polynomial 107, [89, 22, 77], ⟨239, true, (71501/200000)⟩⟩, ⟨.polynomial 56, [88, 86, 27], ⟨245, true, (373621/1000000)⟩⟩, ⟨.polynomial 120, [89, 25, 42], ⟨124, true, (483609/1000000)⟩⟩, ⟨.polynomial 121, [90, 62, 25], ⟨469, false, (590003/1000000)⟩⟩]
def state30 : List Endpoint := [⟨469, false, (590003/1000000)⟩, ⟨124, true, (483609/1000000)⟩, ⟨245, true, (373621/1000000)⟩, ⟨239, true, (71501/200000)⟩, ⟨49, true, (364273/1000000)⟩, ⟨45, true, (86641/250000)⟩, ⟨39, true, (49231/125000)⟩, ⟨38, true, (78169/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 109, [27, 20, 14], ⟨128, true, (372269/1000000)⟩⟩, ⟨.polynomial 111, [19, 83, 45], ⟨134, true, (492371/1000000)⟩⟩, ⟨.polynomial 59, [87, 11, 79], ⟨349, true, (477677/1000000)⟩⟩, ⟨.polynomial 62, [85, 49, 17], ⟨138, true, (84501/250000)⟩⟩, ⟨.polynomial 112, [29, 82, 49], ⟨145, true, (300237/1000000)⟩⟩, ⟨.polynomial 64, [27, 82, 78], ⟨489, true, (184913/500000)⟩⟩, ⟨.polynomial 122, [9, 60], ⟨123, true, (28153/200000)⟩⟩, ⟨.polynomial 66, [2], ⟨134, false, (699763/1000000)⟩⟩]
def state31 : List Endpoint := [⟨134, false, (699763/1000000)⟩, ⟨123, true, (28153/200000)⟩, ⟨489, true, (184913/500000)⟩, ⟨145, true, (300237/1000000)⟩, ⟨138, true, (84501/250000)⟩, ⟨349, true, (477677/1000000)⟩, ⟨134, true, (492371/1000000)⟩, ⟨128, true, (372269/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [6], ⟨145, false, (507629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 100, 30, 52, 16, 101, 93], ⟨368, true, (7679/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 30, 104, 53, 39, 11, 20], ⟨146, true, (25591/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 31, 105, 54, 35, 46, 33], ⟨467, true, (9503/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [82, 32, 106, 55, 16, 102, 6], ⟨469, true, (105807/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [83, 33, 107, 56, 24, 54, 86], ⟨679, true, (113323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 46, 50, 47, 109, 48, 90], ⟨169, true, (40589/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 38, 111, 55, 43, 98], ⟨157, true, (96533/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (96533/1000000)⟩, ⟨169, true, (40589/200000)⟩, ⟨679, true, (113323/1000000)⟩, ⟨469, true, (105807/250000)⟩, ⟨467, true, (9503/50000)⟩, ⟨146, true, (25591/100000)⟩, ⟨368, true, (7679/62500)⟩, ⟨145, false, (507629/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 39, 112, 56, 111, 50, 92], ⟨179, true, (6161/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 7, 111, 50, 59, 56, 32], ⟨167, true, (181543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 5, 44, 109, 116, 47, 113], ⟨16, true, (13539/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [82, 6, 45, 110, 21, 98], ⟨456, true, (195171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 102, 38, 119, 28, 118], ⟨26, true, (65807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 10, 103, 39, 68, 12], ⟨456, false, (366427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [78, 6, 61, 45, 121, 59, 120], ⟨27, true, (111823/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [79, 7, 62, 46, 70, 15], ⟨347, false, (22343/50000)⟩⟩]
def state33 : List Endpoint := [⟨347, false, (22343/50000)⟩, ⟨27, true, (111823/500000)⟩, ⟨456, false, (366427/1000000)⟩, ⟨26, true, (65807/500000)⟩, ⟨456, true, (195171/1000000)⟩, ⟨16, true, (13539/125000)⟩, ⟨167, true, (181543/1000000)⟩, ⟨179, true, (6161/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [79, 6, 62, 106, 107, 47], ⟨356, true, (10427/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [80, 7, 63, 107, 17, 103], ⟨146, false, (420377/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [80, 11, 107, 108, 110, 36, 20], ⟨468, true, (10353/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [79, 10, 104, 105, 0, 41, 39], ⟨678, true, (155031/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [28, 14, 105, 16, 57, 9, 123], ⟨17, true, (110067/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [79, 44, 45, 13, 65, 10, 123], ⟨67, true, (16077/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [79, 103, 104, 46, 127, 37, 36], ⟨37, true, (23927/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 104, 105, 47, 114, 27, 65], ⟨137, true, (49467/125000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (49467/125000)⟩, ⟨37, true, (23927/62500)⟩, ⟨67, true, (16077/100000)⟩, ⟨17, true, (110067/1000000)⟩, ⟨678, true, (155031/1000000)⟩, ⟨468, true, (10353/62500)⟩, ⟨146, false, (420377/1000000)⟩, ⟨356, true, (10427/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨137, true, (49467/125000)⟩, ⟨37, true, (23927/62500)⟩, ⟨67, true, (16077/100000)⟩, ⟨17, true, (110067/1000000)⟩, ⟨678, true, (155031/1000000)⟩, ⟨468, true, (10353/62500)⟩, ⟨146, false, (420377/1000000)⟩, ⟨356, true, (10427/62500)⟩, ⟨347, false, (22343/50000)⟩, ⟨27, true, (111823/500000)⟩, ⟨456, false, (366427/1000000)⟩, ⟨26, true, (65807/500000)⟩, ⟨456, true, (195171/1000000)⟩, ⟨16, true, (13539/125000)⟩, ⟨167, true, (181543/1000000)⟩, ⟨179, true, (6161/50000)⟩, ⟨157, true, (96533/1000000)⟩, ⟨169, true, (40589/200000)⟩, ⟨679, true, (113323/1000000)⟩, ⟨469, true, (105807/250000)⟩, ⟨467, true, (9503/50000)⟩, ⟨146, true, (25591/100000)⟩, ⟨368, true, (7679/62500)⟩, ⟨134, false, (699763/1000000)⟩, ⟨123, true, (28153/200000)⟩, ⟨489, true, (184913/500000)⟩, ⟨349, true, (477677/1000000)⟩, ⟨128, true, (372269/1000000)⟩, ⟨239, true, (71501/200000)⟩, ⟨49, true, (364273/1000000)⟩, ⟨45, true, (86641/250000)⟩, ⟨379, true, (138261/1000000)⟩, ⟨148, true, (75163/250000)⟩, ⟨568, true, (58057/250000)⟩, ⟨168, true, (2457/20000)⟩, ⟨178, true, (55093/250000)⟩, ⟨578, true, (64619/500000)⟩, ⟨29, true, (161983/1000000)⟩, ⟨346, true, (30947/200000)⟩, ⟨69, true, (101663/500000)⟩, ⟨268, true, (51723/500000)⟩, ⟨357, true, (155351/1000000)⟩, ⟨47, true, (35361/250000)⟩, ⟨457, true, (2803/25000)⟩, ⟨126, true, (145973/1000000)⟩, ⟨248, true, (15301/100000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨345, true, (133907/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 31, 35, 36, 37, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 59, 63, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 71, 72, 36, 7, 22, 79], ⟨367, true, (53861/500000)⟩⟩, ⟨.polynomial 0, [10, 95, 87], ⟨25, true, (204823/500000)⟩⟩, ⟨.polynomial 70, [96, 4, 75], ⟨56, true, (34677/100000)⟩⟩, ⟨.polynomial 72, [94, 88, 2], ⟨237, true, (146861/500000)⟩⟩, ⟨.polynomial 2, [93, 91, 16], ⟨245, true, (381171/1000000)⟩⟩, ⟨.polynomial 114, [94, 49, 26], ⟨124, true, (494883/1000000)⟩⟩, ⟨.polynomial 74, [95, 91, 26], ⟨247, true, (18803/50000)⟩⟩, ⟨.polynomial 75, [92, 47, 11], ⟨278, true, (351477/1000000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (351477/1000000)⟩, ⟨247, true, (18803/50000)⟩, ⟨124, true, (494883/1000000)⟩, ⟨245, true, (381171/1000000)⟩, ⟨237, true, (146861/500000)⟩, ⟨56, true, (34677/100000)⟩, ⟨25, true, (204823/500000)⟩, ⟨367, true, (53861/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [46, 88, 29], ⟨134, true, (100729/200000)⟩⟩, ⟨.polynomial 79, [89, 31, 43], ⟨138, true, (169357/500000)⟩⟩, ⟨.polynomial 80, [90, 89, 27], ⟨139, true, (77789/200000)⟩⟩, ⟨.polynomial 81, [54, 87, 27], ⟨145, true, (301653/1000000)⟩⟩, ⟨.polynomial 82, [88, 87, 27], ⟨149, true, (15461/50000)⟩⟩, ⟨.polynomial 83, [29, 86, 27], ⟨156, true, (92769/250000)⟩⟩, ⟨.polynomial 84, [87, 86, 32], ⟨569, true, (299323/1000000)⟩⟩, ⟨.polynomial 8, [105, 103, 43, 60, 72], ⟨234, true, (69773/500000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (69773/500000)⟩, ⟨569, true, (299323/1000000)⟩, ⟨156, true, (92769/250000)⟩, ⟨149, true, (15461/50000)⟩, ⟨145, true, (301653/1000000)⟩, ⟨139, true, (77789/200000)⟩, ⟨138, true, (169357/500000)⟩, ⟨134, true, (100729/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 87, [100, 6, 98, 97, 39], ⟨358, true, (3141/20000)⟩⟩, ⟨.polynomial 88, [99, 6, 43, 7, 40], ⟨389, true, (141453/500000)⟩⟩, ⟨.polynomial 89, [99, 17, 59, 98, 71], ⟨356, true, (167631/1000000)⟩⟩, ⟨.polynomial 90, [3, 97, 14, 101, 65], ⟨248, true, (158257/1000000)⟩⟩, ⟨.polynomial 115, [15, 39, 109, 97, 81], ⟨456, true, (198911/1000000)⟩⟩, ⟨.polynomial 123, [116, 99, 51, 4, 84], ⟨345, true, (2753/20000)⟩⟩, ⟨.polynomial 116, [118, 22, 25, 46, 82], ⟨13, true, (1021/8000)⟩⟩, ⟨.polynomial 19, [119, 10, 116, 17, 82], ⟨14, true, (176267/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (176267/1000000)⟩, ⟨13, true, (1021/8000)⟩, ⟨345, true, (2753/20000)⟩, ⟨456, true, (198911/1000000)⟩, ⟨248, true, (158257/1000000)⟩, ⟨356, true, (167631/1000000)⟩, ⟨389, true, (141453/500000)⟩, ⟨358, true, (3141/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 117, [120, 59, 27, 51, 84], ⟨18, true, (18751/125000)⟩⟩, ⟨.polynomial 20, [2, 99, 118, 106, 77], ⟨15, true, (123203/1000000)⟩⟩, ⟨.polynomial 92, [115, 12, 113, 47, 36], ⟨126, true, (15913/100000)⟩⟩, ⟨.polynomial 93, [116, 12, 114, 46, 37], ⟨269, true, (36677/200000)⟩⟩, ⟨.polynomial 94, [70, 114, 122, 21, 97], ⟨457, true, (23709/200000)⟩⟩, ⟨.polynomial 95, [38, 105, 32, 22, 89], ⟨47, true, (15177/100000)⟩⟩, ⟨.polynomial 124, [26, 105, 23, 61, 38], ⟨279, true, (44371/250000)⟩⟩, ⟨.polynomial 96, [27, 47, 117, 31, 91], ⟨357, true, (159009/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (159009/1000000)⟩, ⟨279, true, (44371/250000)⟩, ⟨47, true, (15177/100000)⟩, ⟨457, true, (23709/200000)⟩, ⟨269, true, (36677/200000)⟩, ⟨126, true, (15913/100000)⟩, ⟨15, true, (123203/1000000)⟩, ⟨18, true, (18751/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 21, [25, 103, 24, 107, 90], ⟨478, true, (190669/1000000)⟩⟩, ⟨.polynomial 24, [70, 20, 126, 121, 98], ⟨129, true, (29401/200000)⟩⟩, ⟨.polynomial 28, [14, 73, 59, 45, 122, 126, 91], ⟨46, true, (170149/1000000)⟩⟩, ⟨.polynomial 125, [67, 126, 25, 124, 117, 8, 58], ⟨268, true, (106121/1000000)⟩⟩, ⟨.polynomial 32, [49, 19, 128, 117, 11, 17, 103], ⟨168, true, (24639/200000)⟩⟩, ⟨.polynomial 118, [2, 26, 56, 14, 66, 117, 60], ⟨69, true, (8807/40000)⟩⟩, ⟨.polynomial 126, [134, 37, 41, 129, 47, 118, 98], ⟨36, true, (50093/500000)⟩⟩, ⟨.polynomial 99, [19, 118, 64, 130, 127, 61, 96], ⟨346, true, (157259/1000000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (157259/1000000)⟩, ⟨36, true, (50093/500000)⟩, ⟨69, true, (8807/40000)⟩, ⟨168, true, (24639/200000)⟩, ⟨268, true, (106121/1000000)⟩, ⟨46, true, (170149/1000000)⟩, ⟨129, true, (29401/200000)⟩, ⟨478, true, (190669/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨346, true, (157259/1000000)⟩, ⟨36, true, (50093/500000)⟩, ⟨69, true, (8807/40000)⟩, ⟨168, true, (24639/200000)⟩, ⟨268, true, (106121/1000000)⟩, ⟨46, true, (170149/1000000)⟩, ⟨129, true, (29401/200000)⟩, ⟨478, true, (190669/1000000)⟩, ⟨357, true, (159009/1000000)⟩, ⟨279, true, (44371/250000)⟩, ⟨47, true, (15177/100000)⟩, ⟨457, true, (23709/200000)⟩, ⟨269, true, (36677/200000)⟩, ⟨126, true, (15913/100000)⟩, ⟨15, true, (123203/1000000)⟩, ⟨18, true, (18751/125000)⟩, ⟨14, true, (176267/1000000)⟩, ⟨13, true, (1021/8000)⟩, ⟨345, true, (2753/20000)⟩, ⟨456, true, (198911/1000000)⟩, ⟨248, true, (158257/1000000)⟩, ⟨356, true, (167631/1000000)⟩, ⟨389, true, (141453/500000)⟩, ⟨358, true, (3141/20000)⟩, ⟨145, true, (301653/1000000)⟩, ⟨139, true, (77789/200000)⟩, ⟨138, true, (169357/500000)⟩, ⟨134, true, (100729/200000)⟩, ⟨247, true, (18803/50000)⟩, ⟨56, true, (34677/100000)⟩, ⟨25, true, (204823/500000)⟩, ⟨367, true, (53861/500000)⟩, ⟨137, true, (49467/125000)⟩, ⟨37, true, (23927/62500)⟩, ⟨17, true, (110067/1000000)⟩, ⟨468, true, (10353/62500)⟩, ⟨146, false, (420377/1000000)⟩, ⟨26, true, (65807/500000)⟩, ⟨167, true, (181543/1000000)⟩, ⟨179, true, (6161/50000)⟩, ⟨157, true, (96533/1000000)⟩, ⟨469, true, (105807/250000)⟩, ⟨467, true, (9503/50000)⟩, ⟨146, true, (25591/100000)⟩, ⟨368, true, (7679/62500)⟩, ⟨134, false, (699763/1000000)⟩, ⟨489, true, (184913/500000)⟩, ⟨379, true, (138261/1000000)⟩, ⟨148, true, (75163/250000)⟩, ⟨568, true, (58057/250000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨135, false, (866093/1000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 33, 37, 38, 39, 40, 41, 43, 45, 46, 51, 54, 55, 56, 59, 60, 61, 62, 63, 65, 71, 72, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 100, [98, 41, 6, 5, 95, 91, 36], ⟨29, true, (34741/200000)⟩⟩, ⟨.polynomial 119, [4, 12, 36, 41, 49, 78, 37], ⟨578, true, (34823/250000)⟩⟩, ⟨.polynomial 101, [88, 41, 48, 34, 24, 82, 61], ⟨178, true, (116537/500000)⟩⟩, ⟨.polynomial 127, [51, 34, 29, 45, 89, 41, 48], ⟨678, true, (81203/500000)⟩⟩, ⟨.polynomial 103, [89, 98, 18, 48, 21, 53, 75], ⟨168, true, (63109/500000)⟩⟩, ⟨.polynomial 104, [23, 0, 29, 49, 90, 40, 50], ⟨568, true, (60519/250000)⟩⟩, ⟨.polynomial 45, [103, 45, 20, 53, 23, 82, 64], ⟨79, true, (33027/250000)⟩⟩, ⟨.polynomial 46, [34, 82, 33, 86, 93, 46, 62], ⟨148, true, (38567/125000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (38567/125000)⟩, ⟨79, true, (33027/250000)⟩, ⟨568, true, (60519/250000)⟩, ⟨168, true, (63109/500000)⟩, ⟨678, true, (81203/500000)⟩, ⟨178, true, (116537/500000)⟩, ⟨578, true, (34823/250000)⟩, ⟨29, true, (34741/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [93, 83, 34, 84, 31, 47, 61], ⟨379, true, (139533/1000000)⟩⟩, ⟨.polynomial 106, [10, 103, 53], ⟨38, true, (6321/20000)⟩⟩, ⟨.polynomial 51, [11, 12, 93], ⟨39, true, (413361/1000000)⟩⟩, ⟨.polynomial 52, [21, 107, 22], ⟨45, true, (72663/200000)⟩⟩, ⟨.polynomial 53, [22, 5, 91], ⟨49, true, (188439/500000)⟩⟩, ⟨.polynomial 107, [106, 25, 96], ⟨239, true, (73877/200000)⟩⟩, ⟨.polynomial 56, [105, 104, 33], ⟨245, true, (384911/1000000)⟩⟩, ⟨.polynomial 120, [106, 28, 58], ⟨124, true, (12701/25000)⟩⟩]
def state41 : List Endpoint := [⟨124, true, (12701/25000)⟩, ⟨245, true, (384911/1000000)⟩, ⟨239, true, (73877/200000)⟩, ⟨49, true, (188439/500000)⟩, ⟨45, true, (72663/200000)⟩, ⟨39, true, (413361/1000000)⟩, ⟨38, true, (6321/20000)⟩, ⟨379, true, (139533/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 121, [107, 28, 57], ⟨249, true, (699613/1000000)⟩⟩, ⟨.polynomial 109, [30, 21, 12], ⟨128, true, (391469/1000000)⟩⟩, ⟨.polynomial 128, [106, 22, 14], ⟨278, true, (361527/1000000)⟩⟩, ⟨.polynomial 111, [19, 103, 62], ⟨134, true, (506169/1000000)⟩⟩, ⟨.polynomial 59, [107, 11, 99], ⟨349, true, (478949/1000000)⟩⟩, ⟨.polynomial 60, [29, 12, 97], ⟨359, true, (195771/500000)⟩⟩, ⟨.polynomial 62, [106, 66, 17], ⟨138, true, (171041/500000)⟩⟩, ⟨.polynomial 112, [34, 103, 63], ⟨145, true, (154039/500000)⟩⟩]
def state42 : List Endpoint := [⟨145, true, (154039/500000)⟩, ⟨138, true, (171041/500000)⟩, ⟨359, true, (195771/500000)⟩, ⟨349, true, (478949/1000000)⟩, ⟨134, true, (506169/1000000)⟩, ⟨278, true, (361527/1000000)⟩, ⟨128, true, (391469/1000000)⟩, ⟨249, true, (699613/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [31, 103, 99], ⟨489, true, (376669/1000000)⟩⟩, ⟨.polynomial 122, [11, 81], ⟨123, true, (72721/500000)⟩⟩, ⟨.polynomial 66, [2], ⟨134, false, (345961/500000)⟩⟩, ⟨.polynomial 66, [7], ⟨145, false, (493831/1000000)⟩⟩, ⟨.polynomial 67, [46], ⟨135, false, (17247/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [103, 120, 34, 66, 19, 121, 115], ⟨368, true, (123323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [102, 34, 124, 67, 46, 14, 22], ⟨146, true, (266949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [103, 35, 125, 68, 41, 59, 38], ⟨467, true, (200581/1000000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (200581/1000000)⟩, ⟨146, true, (266949/1000000)⟩, ⟨368, true, (123323/1000000)⟩, ⟨135, false, (17247/20000)⟩, ⟨145, false, (493831/1000000)⟩, ⟨134, false, (345961/500000)⟩, ⟨123, true, (72721/500000)⟩, ⟨489, true, (376669/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [104, 36, 126, 69, 19, 15, 7], ⟨469, true, (433141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [105, 37, 127, 70, 26, 42, 108], ⟨679, true, (2889/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 55, 63, 35, 129, 59, 112], ⟨169, true, (211491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [106, 43, 131, 68, 49, 120], ⟨157, true, (4857/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [107, 44, 132, 69, 131, 61, 114], ⟨179, true, (62389/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [107, 7, 131, 38, 71, 69, 34], ⟨167, true, (93777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [103, 5, 50, 129, 136, 54, 133], ⟨16, true, (110869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [104, 6, 51, 130, 24, 120], ⟨456, true, (51307/250000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (51307/250000)⟩, ⟨16, true, (110869/1000000)⟩, ⟨167, true, (93777/500000)⟩, ⟨179, true, (62389/500000)⟩, ⟨157, true, (4857/50000)⟩, ⟨169, true, (211491/1000000)⟩, ⟨679, true, (2889/25000)⟩, ⟨469, true, (433141/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (51307/250000)⟩, ⟨16, true, (110869/1000000)⟩, ⟨167, true, (93777/500000)⟩, ⟨179, true, (62389/500000)⟩, ⟨157, true, (4857/50000)⟩, ⟨169, true, (211491/1000000)⟩, ⟨679, true, (2889/25000)⟩, ⟨469, true, (433141/1000000)⟩, ⟨467, true, (200581/1000000)⟩, ⟨146, true, (266949/1000000)⟩, ⟨368, true, (123323/1000000)⟩, ⟨135, false, (17247/20000)⟩, ⟨145, false, (493831/1000000)⟩, ⟨134, false, (345961/500000)⟩, ⟨123, true, (72721/500000)⟩, ⟨489, true, (376669/1000000)⟩, ⟨138, true, (171041/500000)⟩, ⟨359, true, (195771/500000)⟩, ⟨349, true, (478949/1000000)⟩, ⟨278, true, (361527/1000000)⟩, ⟨128, true, (391469/1000000)⟩, ⟨239, true, (73877/200000)⟩, ⟨49, true, (188439/500000)⟩, ⟨45, true, (72663/200000)⟩, ⟨39, true, (413361/1000000)⟩, ⟨38, true, (6321/20000)⟩, ⟨379, true, (139533/1000000)⟩, ⟨148, true, (38567/125000)⟩, ⟨568, true, (60519/250000)⟩, ⟨168, true, (63109/500000)⟩, ⟨178, true, (116537/500000)⟩, ⟨578, true, (34823/250000)⟩, ⟨29, true, (34741/200000)⟩, ⟨346, true, (157259/1000000)⟩, ⟨69, true, (8807/40000)⟩, ⟨46, true, (170149/1000000)⟩, ⟨478, true, (190669/1000000)⟩, ⟨357, true, (159009/1000000)⟩, ⟨47, true, (15177/100000)⟩, ⟨269, true, (36677/200000)⟩, ⟨126, true, (15913/100000)⟩, ⟨18, true, (18751/125000)⟩, ⟨14, true, (176267/1000000)⟩, ⟨345, true, (2753/20000)⟩, ⟨248, true, (158257/1000000)⟩, ⟨139, true, (77789/200000)⟩, ⟨56, true, (34677/100000)⟩, ⟨25, true, (204823/500000)⟩, ⟨367, true, (53861/500000)⟩, ⟨137, true, (49467/125000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 50, 52, 53, 55, 56, 58, 60, 65, 69, 70, 71, 72, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 9, 83, 33, 50, 12], ⟨456, false, (35499/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 5, 50, 38, 99, 48, 98], ⟨27, true, (23831/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 6, 51, 39, 52, 15], ⟨347, false, (436879/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [60, 5, 51, 86, 87, 40], ⟨356, true, (16827/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [61, 6, 52, 87, 17, 83], ⟨146, false, (12959/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [61, 10, 87, 88, 90, 32, 20], ⟨468, true, (10491/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [60, 80, 84, 42, 48, 47, 100], ⟨17, true, (113157/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [60, 37, 38, 11, 53, 8, 100], ⟨67, true, (16753/100000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (16753/100000)⟩, ⟨17, true, (113157/1000000)⟩, ⟨468, true, (10491/62500)⟩, ⟨146, false, (12959/31250)⟩, ⟨356, true, (16827/100000)⟩, ⟨347, false, (436879/1000000)⟩, ⟨27, true, (23831/100000)⟩, ⟨456, false, (35499/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [60, 82, 83, 39, 104, 33, 32], ⟨37, true, (97601/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 83, 84, 40, 93, 25, 54], ⟨137, true, (100503/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 84, 85, 41, 6, 20, 92], ⟨367, true, (13499/125000)⟩⟩, ⟨.polynomial 0, [9, 106, 99], ⟨25, true, (42431/100000)⟩⟩, ⟨.polynomial 70, [107, 4, 88], ⟨56, true, (35353/100000)⟩⟩, ⟨.polynomial 72, [105, 100, 2], ⟨237, true, (36749/125000)⟩⟩, ⟨.polynomial 2, [104, 103, 14], ⟨245, true, (97807/250000)⟩⟩, ⟨.polynomial 114, [105, 55, 24], ⟨124, true, (519079/1000000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (519079/1000000)⟩, ⟨245, true, (97807/250000)⟩, ⟨237, true, (36749/125000)⟩, ⟨56, true, (35353/100000)⟩, ⟨25, true, (42431/100000)⟩, ⟨367, true, (13499/125000)⟩, ⟨137, true, (100503/250000)⟩, ⟨37, true, (97601/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 74, [106, 103, 24], ⟨247, true, (386581/1000000)⟩⟩, ⟨.polynomial 129, [107, 56, 24], ⟨249, true, (354763/500000)⟩⟩, ⟨.polynomial 77, [51, 101, 27], ⟨134, true, (64651/125000)⟩⟩, ⟨.polynomial 79, [102, 29, 48], ⟨138, true, (342541/1000000)⟩⟩, ⟨.polynomial 80, [103, 102, 25], ⟨139, true, (397491/1000000)⟩⟩, ⟨.polynomial 82, [100, 99, 24], ⟨149, true, (155389/500000)⟩⟩, ⟨.polynomial 83, [26, 98, 24], ⟨156, true, (188847/500000)⟩⟩, ⟨.polynomial 84, [99, 98, 29], ⟨569, true, (7539/25000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (7539/25000)⟩, ⟨156, true, (188847/500000)⟩, ⟨149, true, (155389/500000)⟩, ⟨139, true, (397491/1000000)⟩, ⟨138, true, (342541/1000000)⟩, ⟨134, true, (64651/125000)⟩, ⟨249, true, (354763/500000)⟩, ⟨247, true, (386581/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 8, [115, 6, 45, 68, 84], ⟨234, true, (145631/1000000)⟩⟩, ⟨.polynomial 87, [68, 5, 110, 109, 38], ⟨358, true, (161423/1000000)⟩⟩, ⟨.polynomial 88, [111, 5, 44, 6, 39], ⟨389, true, (290533/1000000)⟩⟩, ⟨.polynomial 89, [111, 16, 64, 110, 84], ⟨356, true, (168623/1000000)⟩⟩, ⟨.polynomial 90, [3, 109, 13, 113, 78], ⟨248, true, (163163/1000000)⟩⟩, ⟨.polynomial 115, [14, 36, 119, 109, 93], ⟨456, true, (20843/100000)⟩⟩, ⟨.polynomial 123, [126, 111, 53, 4, 96], ⟨345, true, (35633/250000)⟩⟩, ⟨.polynomial 116, [128, 21, 24, 45, 94], ⟨13, true, (65701/500000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (65701/500000)⟩, ⟨345, true, (35633/250000)⟩, ⟨456, true, (20843/100000)⟩, ⟨248, true, (163163/1000000)⟩, ⟨356, true, (168623/1000000)⟩, ⟨389, true, (290533/1000000)⟩, ⟨358, true, (161423/1000000)⟩, ⟨234, true, (145631/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 19, [129, 10, 126, 16, 94], ⟨14, true, (181913/1000000)⟩⟩, ⟨.polynomial 117, [130, 63, 26, 53, 96], ⟨18, true, (161/1000)⟩⟩, ⟨.polynomial 20, [2, 111, 128, 118, 90], ⟨15, true, (12377/100000)⟩⟩, ⟨.polynomial 130, [70, 124, 22, 125, 34], ⟨26, true, (137193/1000000)⟩⟩, ⟨.polynomial 92, [126, 13, 125, 45, 35], ⟨126, true, (168883/1000000)⟩⟩, ⟨.polynomial 93, [127, 13, 126, 44, 36], ⟨269, true, (48119/250000)⟩⟩, ⟨.polynomial 94, [76, 126, 133, 21, 110], ⟨457, true, (123321/1000000)⟩⟩, ⟨.polynomial 95, [37, 118, 32, 22, 102], ⟨47, true, (160839/1000000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (160839/1000000)⟩, ⟨457, true, (123321/1000000)⟩, ⟨269, true, (48119/250000)⟩, ⟨126, true, (168883/1000000)⟩, ⟨26, true, (137193/1000000)⟩, ⟨15, true, (12377/100000)⟩, ⟨18, true, (161/1000)⟩, ⟨14, true, (181913/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨47, true, (160839/1000000)⟩, ⟨457, true, (123321/1000000)⟩, ⟨269, true, (48119/250000)⟩, ⟨126, true, (168883/1000000)⟩, ⟨26, true, (137193/1000000)⟩, ⟨15, true, (12377/100000)⟩, ⟨18, true, (161/1000)⟩, ⟨14, true, (181913/1000000)⟩, ⟨13, true, (65701/500000)⟩, ⟨345, true, (35633/250000)⟩, ⟨456, true, (20843/100000)⟩, ⟨248, true, (163163/1000000)⟩, ⟨356, true, (168623/1000000)⟩, ⟨389, true, (290533/1000000)⟩, ⟨358, true, (161423/1000000)⟩, ⟨149, true, (155389/500000)⟩, ⟨139, true, (397491/1000000)⟩, ⟨138, true, (342541/1000000)⟩, ⟨134, true, (64651/125000)⟩, ⟨249, true, (354763/500000)⟩, ⟨247, true, (386581/1000000)⟩, ⟨237, true, (36749/125000)⟩, ⟨56, true, (35353/100000)⟩, ⟨25, true, (42431/100000)⟩, ⟨367, true, (13499/125000)⟩, ⟨137, true, (100503/250000)⟩, ⟨37, true, (97601/250000)⟩, ⟨17, true, (113157/1000000)⟩, ⟨468, true, (10491/62500)⟩, ⟨146, false, (12959/31250)⟩, ⟨347, false, (436879/1000000)⟩, ⟨27, true, (23831/100000)⟩, ⟨16, true, (110869/1000000)⟩, ⟨167, true, (93777/500000)⟩, ⟨179, true, (62389/500000)⟩, ⟨157, true, (4857/50000)⟩, ⟨169, true, (211491/1000000)⟩, ⟨469, true, (433141/1000000)⟩, ⟨467, true, (200581/1000000)⟩, ⟨146, true, (266949/1000000)⟩, ⟨368, true, (123323/1000000)⟩, ⟨135, false, (17247/20000)⟩, ⟨134, false, (345961/500000)⟩, ⟨489, true, (376669/1000000)⟩, ⟨359, true, (195771/500000)⟩, ⟨278, true, (361527/1000000)⟩, ⟨49, true, (188439/500000)⟩, ⟨379, true, (139533/1000000)⟩, ⟨148, true, (38567/125000)⟩, ⟨568, true, (60519/250000)⟩, ⟨29, true, (34741/200000)⟩, ⟨69, true, (8807/40000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨158, false, (826997655447/1000000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 55, 57, 59, 62, 66, 67, 68, 72, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 124, [21, 80, 20, 47, 30], ⟨279, true, (186051/1000000)⟩⟩, ⟨.polynomial 96, [22, 36, 91, 26, 66], ⟨357, true, (40233/250000)⟩⟩, ⟨.polynomial 21, [22, 78, 47, 82, 65], ⟨478, true, (9803/50000)⟩⟩, ⟨.polynomial 24, [53, 18, 99, 22, 73], ⟨129, true, (153853/1000000)⟩⟩, ⟨.polynomial 28, [15, 55, 47, 8, 23, 99, 66], ⟨46, true, (22467/125000)⟩⟩, ⟨.polynomial 131, [84, 31, 21, 102, 49, 32, 46], ⟨79, true, (34087/250000)⟩⟩, ⟨.polynomial 125, [54, 100, 23, 98, 93, 9, 48], ⟨268, true, (110209/1000000)⟩⟩, ⟨.polynomial 32, [39, 21, 102, 93, 13, 19, 79], ⟨168, true, (12653/100000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (12653/100000)⟩, ⟨268, true, (110209/1000000)⟩, ⟨79, true, (34087/250000)⟩, ⟨46, true, (22467/125000)⟩, ⟨129, true, (153853/1000000)⟩, ⟨478, true, (9803/50000)⟩, ⟨357, true, (40233/250000)⟩, ⟨279, true, (186051/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 118, [3, 24, 45, 16, 54, 93, 50], ⟨69, true, (118083/500000)⟩⟩, ⟨.polynomial 126, [108, 33, 36, 103, 40, 94, 74], ⟨36, true, (104277/1000000)⟩⟩, ⟨.polynomial 99, [21, 94, 53, 104, 29, 50, 72], ⟨346, true, (161151/1000000)⟩⟩, ⟨.polynomial 100, [110, 48, 7, 6, 107, 103, 40], ⟨29, true, (92339/500000)⟩⟩, ⟨.polynomial 119, [4, 13, 40, 47, 60, 90, 41], ⟨578, true, (146141/1000000)⟩⟩, ⟨.polynomial 101, [100, 47, 56, 38, 26, 94, 73], ⟨178, true, (3759/15625)⟩⟩, ⟨.polynomial 127, [62, 38, 31, 52, 101, 47, 56], ⟨678, true, (86331/500000)⟩⟩, ⟨.polynomial 103, [101, 110, 20, 55, 23, 64, 87], ⟨168, true, (128871/1000000)⟩⟩]
def state51 : List Endpoint := [⟨168, true, (128871/1000000)⟩, ⟨678, true, (86331/500000)⟩, ⟨178, true, (3759/15625)⟩, ⟨578, true, (146141/1000000)⟩, ⟨29, true, (92339/500000)⟩, ⟨346, true, (161151/1000000)⟩, ⟨36, true, (104277/1000000)⟩, ⟨69, true, (118083/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 105, [64, 100, 33, 53, 103, 52, 58], ⟨689, true, (11373/40000)⟩⟩, ⟨.polynomial 46, [35, 93, 34, 97, 104, 51, 74], ⟨148, true, (31459/100000)⟩⟩, ⟨.polynomial 47, [104, 94, 35, 95, 32, 52, 73], ⟨379, true, (140919/1000000)⟩⟩, ⟨.polynomial 106, [9, 114, 59], ⟨38, true, (1603/5000)⟩⟩, ⟨.polynomial 51, [10, 11, 104], ⟨39, true, (433443/1000000)⟩⟩, ⟨.polynomial 52, [21, 118, 22], ⟨45, true, (9429/25000)⟩⟩, ⟨.polynomial 53, [22, 16, 102], ⟨49, true, (390187/1000000)⟩⟩, ⟨.polynomial 107, [117, 25, 107], ⟨239, true, (94619/250000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (94619/250000)⟩, ⟨49, true, (390187/1000000)⟩, ⟨45, true, (9429/25000)⟩, ⟨39, true, (433443/1000000)⟩, ⟨38, true, (1603/5000)⟩, ⟨379, true, (140919/1000000)⟩, ⟨148, true, (31459/100000)⟩, ⟨689, true, (11373/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 56, [116, 115, 34], ⟨245, true, (39443/100000)⟩⟩, ⟨.polynomial 120, [117, 28, 64], ⟨124, true, (8263/15625)⟩⟩, ⟨.polynomial 121, [118, 28, 63], ⟨249, true, (718617/1000000)⟩⟩, ⟨.polynomial 121, [119, 93, 29], ⟨469, false, (71129/125000)⟩⟩, ⟨.polynomial 109, [31, 21, 12], ⟨128, true, (407963/1000000)⟩⟩, ⟨.polynomial 128, [118, 22, 14], ⟨278, true, (375871/1000000)⟩⟩, ⟨.polynomial 111, [19, 115, 69], ⟨134, true, (5211/10000)⟩⟩, ⟨.polynomial 59, [119, 12, 111], ⟨349, true, (96067/200000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (96067/200000)⟩, ⟨134, true, (5211/10000)⟩, ⟨278, true, (375871/1000000)⟩, ⟨128, true, (407963/1000000)⟩, ⟨469, false, (71129/125000)⟩, ⟨249, true, (718617/1000000)⟩, ⟨124, true, (8263/15625)⟩, ⟨245, true, (39443/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨349, true, (96067/200000)⟩, ⟨134, true, (5211/10000)⟩, ⟨278, true, (375871/1000000)⟩, ⟨128, true, (407963/1000000)⟩, ⟨469, false, (71129/125000)⟩, ⟨249, true, (718617/1000000)⟩, ⟨124, true, (8263/15625)⟩, ⟨245, true, (39443/100000)⟩, ⟨239, true, (94619/250000)⟩, ⟨49, true, (390187/1000000)⟩, ⟨45, true, (9429/25000)⟩, ⟨39, true, (433443/1000000)⟩, ⟨38, true, (1603/5000)⟩, ⟨379, true, (140919/1000000)⟩, ⟨148, true, (31459/100000)⟩, ⟨689, true, (11373/40000)⟩, ⟨168, true, (128871/1000000)⟩, ⟨178, true, (3759/15625)⟩, ⟨578, true, (146141/1000000)⟩, ⟨29, true, (92339/500000)⟩, ⟨346, true, (161151/1000000)⟩, ⟨36, true, (104277/1000000)⟩, ⟨69, true, (118083/500000)⟩, ⟨268, true, (110209/1000000)⟩, ⟨79, true, (34087/250000)⟩, ⟨46, true, (22467/125000)⟩, ⟨478, true, (9803/50000)⟩, ⟨357, true, (40233/250000)⟩, ⟨279, true, (186051/1000000)⟩, ⟨47, true, (160839/1000000)⟩, ⟨457, true, (123321/1000000)⟩, ⟨269, true, (48119/250000)⟩, ⟨126, true, (168883/1000000)⟩, ⟨26, true, (137193/1000000)⟩, ⟨15, true, (12377/100000)⟩, ⟨18, true, (161/1000)⟩, ⟨14, true, (181913/1000000)⟩, ⟨345, true, (35633/250000)⟩, ⟨248, true, (163163/1000000)⟩, ⟨356, true, (168623/1000000)⟩, ⟨139, true, (397491/1000000)⟩, ⟨247, true, (386581/1000000)⟩, ⟨56, true, (35353/100000)⟩, ⟨25, true, (42431/100000)⟩, ⟨367, true, (13499/125000)⟩, ⟨137, true, (100503/250000)⟩, ⟨37, true, (97601/250000)⟩, ⟨17, true, (113157/1000000)⟩, ⟨157, true, (4857/50000)⟩, ⟨368, true, (123323/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 48, 52, 54, 55, 56, 57, 58, 59, 67, 72, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 62, [82, 49, 16], ⟨138, true, (172597/500000)⟩⟩, ⟨.polynomial 112, [31, 79, 49], ⟨145, true, (313461/1000000)⟩⟩, ⟨.polynomial 64, [28, 79, 75], ⟨489, true, (19103/50000)⟩⟩, ⟨.polynomial 122, [11, 58], ⟨123, true, (74511/500000)⟩⟩, ⟨.polynomial 66, [2], ⟨134, false, (686539/1000000)⟩⟩, ⟨.polynomial 66, [6], ⟨145, false, (4789/10000)⟩⟩, ⟨.polynomial 67, [43], ⟨135, false, (214367/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 96, 32, 40, 19, 97, 91], ⟨368, true, (123941/1000000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (123941/1000000)⟩, ⟨135, false, (214367/250000)⟩, ⟨145, false, (4789/10000)⟩, ⟨134, false, (686539/1000000)⟩, ⟨123, true, (74511/500000)⟩, ⟨489, true, (19103/50000)⟩, ⟨145, true, (313461/1000000)⟩, ⟨138, true, (172597/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 31, 100, 41, 44, 14, 22], ⟨146, true, (276733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 32, 101, 42, 38, 50, 35], ⟨467, true, (209363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [80, 33, 102, 43, 19, 15, 7], ⟨469, true, (55319/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [81, 34, 103, 44, 35, 39, 84], ⟨679, true, (23647/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 51, 54, 33, 105, 52, 88], ⟨169, true, (21729/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 40, 107, 59, 47, 96], ⟨157, true, (97519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 41, 108, 60, 107, 54, 90], ⟨179, true, (25139/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 7, 107, 36, 62, 60, 32], ⟨167, true, (96577/500000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (96577/500000)⟩, ⟨179, true, (25139/200000)⟩, ⟨157, true, (97519/1000000)⟩, ⟨169, true, (21729/100000)⟩, ⟨679, true, (23647/200000)⟩, ⟨469, true, (55319/125000)⟩, ⟨467, true, (209363/1000000)⟩, ⟨146, true, (276733/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [79, 5, 47, 105, 112, 52, 109], ⟨16, true, (113027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [80, 6, 48, 106, 80], ⟨269, false, (79739/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [81, 7, 49, 107, 25, 97], ⟨456, true, (214397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [82, 8, 50, 108, 78, 16], ⟨689, false, (241487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 11, 102, 40, 15], ⟨346, false, (158403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 12, 103, 41, 71, 15], ⟨456, false, (172167/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 8, 67, 49, 119, 65, 118], ⟨27, true, (24833/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 9, 68, 50, 73, 18], ⟨347, false, (8601/20000)⟩⟩]
def state56 : List Endpoint := [⟨347, false, (8601/20000)⟩, ⟨27, true, (24833/100000)⟩, ⟨456, false, (172167/500000)⟩, ⟨346, false, (158403/500000)⟩, ⟨689, false, (241487/500000)⟩, ⟨456, true, (214397/1000000)⟩, ⟨269, false, (79739/250000)⟩, ⟨16, true, (113027/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [80, 8, 68, 106, 107, 51], ⟨356, true, (168959/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [81, 9, 69, 107, 20, 103], ⟨146, false, (410987/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [81, 13, 107, 108, 110, 40, 23], ⟨468, true, (42393/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 13, 105, 57, 52, 69, 10], ⟨67, true, (34663/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [81, 101, 105, 54, 64, 63, 121], ⟨17, true, (28887/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [81, 102, 103, 47, 124, 41, 40], ⟨37, true, (398791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 103, 104, 48, 113, 29, 70], ⟨137, true, (81277/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [83, 104, 105, 49, 6, 23, 112], ⟨367, true, (108177/1000000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (108177/1000000)⟩, ⟨137, true, (81277/200000)⟩, ⟨37, true, (398791/1000000)⟩, ⟨17, true, (28887/250000)⟩, ⟨67, true, (34663/200000)⟩, ⟨468, true, (42393/250000)⟩, ⟨146, false, (410987/1000000)⟩, ⟨356, true, (168959/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨367, true, (108177/1000000)⟩, ⟨137, true, (81277/200000)⟩, ⟨37, true, (398791/1000000)⟩, ⟨17, true, (28887/250000)⟩, ⟨67, true, (34663/200000)⟩, ⟨468, true, (42393/250000)⟩, ⟨146, false, (410987/1000000)⟩, ⟨347, false, (8601/20000)⟩, ⟨27, true, (24833/100000)⟩, ⟨456, false, (172167/500000)⟩, ⟨346, false, (158403/500000)⟩, ⟨689, false, (241487/500000)⟩, ⟨456, true, (214397/1000000)⟩, ⟨269, false, (79739/250000)⟩, ⟨167, true, (96577/500000)⟩, ⟨179, true, (25139/200000)⟩, ⟨157, true, (97519/1000000)⟩, ⟨169, true, (21729/100000)⟩, ⟨679, true, (23647/200000)⟩, ⟨469, true, (55319/125000)⟩, ⟨467, true, (209363/1000000)⟩, ⟨146, true, (276733/1000000)⟩, ⟨368, true, (123941/1000000)⟩, ⟨134, false, (686539/1000000)⟩, ⟨123, true, (74511/500000)⟩, ⟨489, true, (19103/50000)⟩, ⟨349, true, (96067/200000)⟩, ⟨278, true, (375871/1000000)⟩, ⟨128, true, (407963/1000000)⟩, ⟨469, false, (71129/125000)⟩, ⟨239, true, (94619/250000)⟩, ⟨49, true, (390187/1000000)⟩, ⟨45, true, (9429/25000)⟩, ⟨379, true, (140919/1000000)⟩, ⟨148, true, (31459/100000)⟩, ⟨689, true, (11373/40000)⟩, ⟨168, true, (128871/1000000)⟩, ⟨178, true, (3759/15625)⟩, ⟨29, true, (92339/500000)⟩, ⟨346, true, (161151/1000000)⟩, ⟨69, true, (118083/500000)⟩, ⟨46, true, (22467/125000)⟩, ⟨357, true, (40233/250000)⟩, ⟨47, true, (160839/1000000)⟩, ⟨457, true, (123321/1000000)⟩, ⟨269, true, (48119/250000)⟩, ⟨126, true, (168883/1000000)⟩, ⟨345, true, (35633/250000)⟩, ⟨248, true, (163163/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 34, 35, 36, 40, 41, 42, 45, 46, 47, 48, 49, 51, 52, 54, 57, 59, 61, 62, 63, 64, 69, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 0, [8, 93, 86], ⟨25, true, (43433/100000)⟩⟩, ⟨.polynomial 70, [94, 5, 75], ⟨56, true, (71863/200000)⟩⟩, ⟨.polynomial 72, [92, 87, 2], ⟨237, true, (294177/1000000)⟩⟩, ⟨.polynomial 2, [91, 90, 15], ⟨245, true, (400397/1000000)⟩⟩, ⟨.polynomial 114, [92, 50, 25], ⟨124, true, (67327/125000)⟩⟩, ⟨.polynomial 74, [93, 90, 25], ⟨247, true, (395363/1000000)⟩⟩, ⟨.polynomial 129, [94, 51, 25], ⟨249, true, (182007/250000)⟩⟩, ⟨.polynomial 77, [46, 88, 28], ⟨134, true, (132721/250000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (132721/250000)⟩, ⟨249, true, (182007/250000)⟩, ⟨247, true, (395363/1000000)⟩, ⟨124, true, (67327/125000)⟩, ⟨245, true, (400397/1000000)⟩, ⟨237, true, (294177/1000000)⟩, ⟨56, true, (71863/200000)⟩, ⟨25, true, (43433/100000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [89, 30, 44], ⟨138, true, (86453/250000)⟩⟩, ⟨.polynomial 80, [90, 89, 26], ⟨139, true, (40329/100000)⟩⟩, ⟨.polynomial 81, [54, 87, 26], ⟨145, true, (3923/12500)⟩⟩, ⟨.polynomial 82, [88, 87, 26], ⟨149, true, (62339/200000)⟩⟩, ⟨.polynomial 83, [28, 86, 26], ⟨156, true, (383673/1000000)⟩⟩, ⟨.polynomial 84, [87, 86, 31], ⟨569, true, (60847/200000)⟩⟩, ⟨.polynomial 8, [103, 7, 44, 62, 72], ⟨234, true, (75751/500000)⟩⟩, ⟨.polynomial 87, [62, 6, 98, 97, 38], ⟨358, true, (41451/250000)⟩⟩]
def state59 : List Endpoint := [⟨358, true, (41451/250000)⟩, ⟨234, true, (75751/500000)⟩, ⟨569, true, (60847/200000)⟩, ⟨156, true, (383673/1000000)⟩, ⟨149, true, (62339/200000)⟩, ⟨145, true, (3923/12500)⟩, ⟨139, true, (40329/100000)⟩, ⟨138, true, (86453/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 88, [99, 6, 42, 7, 39], ⟨389, true, (4634/15625)⟩⟩, ⟨.polynomial 89, [99, 17, 59, 98, 72], ⟨356, true, (423/2500)⟩⟩, ⟨.polynomial 90, [3, 97, 14, 101, 67], ⟨248, true, (83867/500000)⟩⟩, ⟨.polynomial 123, [113, 98, 51, 3, 83], ⟨345, true, (14703/100000)⟩⟩, ⟨.polynomial 116, [115, 21, 23, 44, 81], ⟨13, true, (134253/1000000)⟩⟩, ⟨.polynomial 19, [116, 9, 113, 16, 81], ⟨14, true, (46599/250000)⟩⟩, ⟨.polynomial 117, [117, 59, 25, 50, 83], ⟨18, true, (84819/500000)⟩⟩, ⟨.polynomial 20, [2, 98, 115, 105, 77], ⟨15, true, (124197/1000000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (124197/1000000)⟩, ⟨18, true, (84819/500000)⟩, ⟨14, true, (46599/250000)⟩, ⟨13, true, (134253/1000000)⟩, ⟨345, true, (14703/100000)⟩, ⟨248, true, (83867/500000)⟩, ⟨356, true, (423/2500)⟩, ⟨389, true, (4634/15625)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 130, [65, 111, 22, 112, 33], ⟨26, true, (14559/100000)⟩⟩, ⟨.polynomial 92, [113, 12, 112, 46, 34], ⟨126, true, (89183/500000)⟩⟩, ⟨.polynomial 93, [114, 12, 113, 45, 35], ⟨269, true, (201697/1000000)⟩⟩, ⟨.polynomial 93, [115, 13, 114, 46, 40], ⟨456, true, (43549/200000)⟩⟩, ⟨.polynomial 94, [71, 114, 121, 22, 98], ⟨457, true, (12741/100000)⟩⟩, ⟨.polynomial 95, [37, 106, 32, 23, 90], ⟨47, true, (33569/200000)⟩⟩, ⟨.polynomial 132, [32, 106, 0, 63, 37], ⟨79, true, (141239/1000000)⟩⟩, ⟨.polynomial 124, [28, 107, 25, 64, 38], ⟨279, true, (193169/1000000)⟩⟩]
def state61 : List Endpoint := [⟨279, true, (193169/1000000)⟩, ⟨79, true, (141239/1000000)⟩, ⟨47, true, (33569/200000)⟩, ⟨457, true, (12741/100000)⟩, ⟨456, true, (43549/200000)⟩, ⟨269, true, (201697/1000000)⟩, ⟨126, true, (89183/500000)⟩, ⟨26, true, (14559/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 96, [29, 48, 118, 33, 93], ⟨357, true, (162241/1000000)⟩⟩, ⟨.polynomial 21, [27, 105, 60, 109, 92], ⟨478, true, (202121/1000000)⟩⟩, ⟨.polynomial 24, [72, 22, 126, 27, 100], ⟨129, true, (3213/20000)⟩⟩, ⟨.polynomial 133, [59, 128, 36, 34, 32, 11, 103], ⟨127, true, (261981/1000000)⟩⟩, ⟨.polynomial 134, [59, 100, 27, 68, 119, 12, 130], ⟨148, false, (650419/1000000)⟩⟩, ⟨.polynomial 28, [18, 77, 62, 12, 30, 128, 95], ⟨46, true, (190687/1000000)⟩⟩, ⟨.polynomial 125, [72, 128, 29, 126, 121, 12, 61], ⟨268, true, (113621/1000000)⟩⟩, ⟨.polynomial 135, [1, 40, 59, 18, 9, 120, 62], ⟨67, true, (176551/1000000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (176551/1000000)⟩, ⟨268, true, (113621/1000000)⟩, ⟨46, true, (190687/1000000)⟩, ⟨148, false, (650419/1000000)⟩, ⟨127, true, (261981/1000000)⟩, ⟨129, true, (3213/20000)⟩, ⟨478, true, (202121/1000000)⟩, ⟨357, true, (162241/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (176551/1000000)⟩, ⟨268, true, (113621/1000000)⟩, ⟨46, true, (190687/1000000)⟩, ⟨148, false, (650419/1000000)⟩, ⟨127, true, (261981/1000000)⟩, ⟨129, true, (3213/20000)⟩, ⟨478, true, (202121/1000000)⟩, ⟨357, true, (162241/1000000)⟩, ⟨279, true, (193169/1000000)⟩, ⟨79, true, (141239/1000000)⟩, ⟨47, true, (33569/200000)⟩, ⟨457, true, (12741/100000)⟩, ⟨456, true, (43549/200000)⟩, ⟨269, true, (201697/1000000)⟩, ⟨126, true, (89183/500000)⟩, ⟨26, true, (14559/100000)⟩, ⟨15, true, (124197/1000000)⟩, ⟨18, true, (84819/500000)⟩, ⟨14, true, (46599/250000)⟩, ⟨13, true, (134253/1000000)⟩, ⟨345, true, (14703/100000)⟩, ⟨248, true, (83867/500000)⟩, ⟨356, true, (423/2500)⟩, ⟨389, true, (4634/15625)⟩, ⟨145, true, (3923/12500)⟩, ⟨139, true, (40329/100000)⟩, ⟨138, true, (86453/250000)⟩, ⟨134, true, (132721/250000)⟩, ⟨249, true, (182007/250000)⟩, ⟨247, true, (395363/1000000)⟩, ⟨25, true, (43433/100000)⟩, ⟨367, true, (108177/1000000)⟩, ⟨137, true, (81277/200000)⟩, ⟨37, true, (398791/1000000)⟩, ⟨17, true, (28887/250000)⟩, ⟨468, true, (42393/250000)⟩, ⟨146, false, (410987/1000000)⟩, ⟨27, true, (24833/100000)⟩, ⟨346, false, (158403/500000)⟩, ⟨689, false, (241487/500000)⟩, ⟨167, true, (96577/500000)⟩, ⟨179, true, (25139/200000)⟩, ⟨157, true, (97519/1000000)⟩, ⟨169, true, (21729/100000)⟩, ⟨469, true, (55319/125000)⟩, ⟨467, true, (209363/1000000)⟩, ⟨146, true, (276733/1000000)⟩, ⟨368, true, (123941/1000000)⟩, ⟨134, false, (686539/1000000)⟩, ⟨489, true, (19103/50000)⟩, ⟨469, false, (71129/125000)⟩, ⟨49, true, (390187/1000000)⟩, ⟨148, true, (31459/100000)⟩, ⟨689, true, (11373/40000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨349, false, (771459719/976562500)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12320832051/50000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 31, 32, 33, 34, 39, 40, 41, 42, 43, 45, 46, 48, 50, 51, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 69, 71, 74, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 118, [2, 25, 44, 19, 51, 86, 48], ⟨69, true, (251411/1000000)⟩⟩, ⟨.polynomial 126, [101, 32, 35, 96, 38, 87, 67], ⟨36, true, (21427/200000)⟩⟩, ⟨.polynomial 99, [23, 87, 51, 97, 30, 49, 65], ⟨346, true, (20679/125000)⟩⟩, ⟨.polynomial 100, [103, 47, 8, 5, 100, 96, 39], ⟨29, true, (48931/250000)⟩⟩, ⟨.polynomial 136, [39, 82, 57, 15, 53, 83, 54], ⟨578, true, (76909/500000)⟩⟩, ⟨.polynomial 101, [93, 46, 54, 37, 28, 87, 66], ⟨178, true, (123127/500000)⟩⟩, ⟨.polynomial 127, [58, 37, 32, 51, 94, 46, 54], ⟨678, true, (181191/1000000)⟩⟩, ⟨.polynomial 137, [107, 0, 11, 103, 41, 8, 82], ⟨168, true, (4183/31250)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (4183/31250)⟩, ⟨678, true, (181191/1000000)⟩, ⟨178, true, (123127/500000)⟩, ⟨578, true, (76909/500000)⟩, ⟨29, true, (48931/250000)⟩, ⟨346, true, (20679/125000)⟩, ⟨36, true, (21427/200000)⟩, ⟨69, true, (251411/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 104, [28, 0, 32, 55, 95, 43, 56], ⟨568, true, (256739/1000000)⟩⟩, ⟨.polynomial 138, [97, 22, 30, 94, 103, 53, 48], ⟨234, true, (2443/15625)⟩⟩, ⟨.polynomial 105, [62, 95, 36, 54, 98, 53, 58], ⟨689, true, (73741/250000)⟩⟩, ⟨.polynomial 46, [38, 88, 37, 92, 99, 52, 69], ⟨148, true, (320299/1000000)⟩⟩, ⟨.polynomial 46, [39, 89, 38, 93, 100, 53, 15], ⟨379, true, (71663/500000)⟩⟩, ⟨.polynomial 106, [11, 109, 60], ⟨38, true, (81019/250000)⟩⟩, ⟨.polynomial 51, [12, 13, 99], ⟨39, true, (225773/500000)⟩⟩, ⟨.polynomial 52, [25, 113, 26], ⟨45, true, (77651/200000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (77651/200000)⟩, ⟨39, true, (225773/500000)⟩, ⟨38, true, (81019/250000)⟩, ⟨379, true, (71663/500000)⟩, ⟨148, true, (320299/1000000)⟩, ⟨689, true, (73741/250000)⟩, ⟨234, true, (2443/15625)⟩, ⟨568, true, (256739/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [26, 25, 97], ⟨49, true, (100521/250000)⟩⟩, ⟨.polynomial 54, [115, 17, 96], ⟨56, true, (362551/1000000)⟩⟩, ⟨.polynomial 107, [113, 31, 103], ⟨239, true, (387697/1000000)⟩⟩, ⟨.polynomial 56, [112, 111, 31], ⟨245, true, (80749/200000)⟩⟩, ⟨.polynomial 120, [113, 34, 66], ⟨124, true, (548099/1000000)⟩⟩, ⟨.polynomial 121, [114, 34, 65], ⟨249, true, (737249/1000000)⟩⟩, ⟨.polynomial 121, [115, 89, 35], ⟨469, false, (559811/1000000)⟩⟩, ⟨.polynomial 109, [37, 24, 15], ⟨128, true, (425843/1000000)⟩⟩]
def state65 : List Endpoint := [⟨128, true, (425843/1000000)⟩, ⟨469, false, (559811/1000000)⟩, ⟨249, true, (737249/1000000)⟩, ⟨124, true, (548099/1000000)⟩, ⟨245, true, (80749/200000)⟩, ⟨239, true, (387697/1000000)⟩, ⟨56, true, (362551/1000000)⟩, ⟨49, true, (100521/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 128, [114, 25, 17], ⟨278, true, (96953/250000)⟩⟩, ⟨.polynomial 111, [22, 111, 71], ⟨134, true, (107033/200000)⟩⟩, ⟨.polynomial 139, [64, 111, 3], ⟨349, false, (783617/1000000)⟩⟩, ⟨.polynomial 59, [116, 14, 108], ⟨349, true, (241371/500000)⟩⟩, ⟨.polynomial 62, [114, 75, 20], ⟨138, true, (350797/1000000)⟩⟩, ⟨.polynomial 112, [40, 111, 71], ⟨145, true, (317929/1000000)⟩⟩, ⟨.polynomial 64, [36, 111, 107], ⟨489, true, (388121/1000000)⟩⟩, ⟨.polynomial 140, [0, 8], ⟨468, true, (175731/1000000)⟩⟩]
def state66 : List Endpoint := [⟨468, true, (175731/1000000)⟩, ⟨489, true, (388121/1000000)⟩, ⟨145, true, (317929/1000000)⟩, ⟨138, true, (350797/1000000)⟩, ⟨349, true, (241371/500000)⟩, ⟨349, false, (783617/1000000)⟩, ⟨134, true, (107033/200000)⟩, ⟨278, true, (96953/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨468, true, (175731/1000000)⟩, ⟨489, true, (388121/1000000)⟩, ⟨145, true, (317929/1000000)⟩, ⟨138, true, (350797/1000000)⟩, ⟨349, true, (241371/500000)⟩, ⟨349, false, (783617/1000000)⟩, ⟨134, true, (107033/200000)⟩, ⟨278, true, (96953/250000)⟩, ⟨128, true, (425843/1000000)⟩, ⟨469, false, (559811/1000000)⟩, ⟨249, true, (737249/1000000)⟩, ⟨124, true, (548099/1000000)⟩, ⟨245, true, (80749/200000)⟩, ⟨239, true, (387697/1000000)⟩, ⟨56, true, (362551/1000000)⟩, ⟨49, true, (100521/250000)⟩, ⟨45, true, (77651/200000)⟩, ⟨39, true, (225773/500000)⟩, ⟨38, true, (81019/250000)⟩, ⟨379, true, (71663/500000)⟩, ⟨148, true, (320299/1000000)⟩, ⟨689, true, (73741/250000)⟩, ⟨234, true, (2443/15625)⟩, ⟨568, true, (256739/1000000)⟩, ⟨168, true, (4183/31250)⟩, ⟨178, true, (123127/500000)⟩, ⟨578, true, (76909/500000)⟩, ⟨29, true, (48931/250000)⟩, ⟨346, true, (20679/125000)⟩, ⟨36, true, (21427/200000)⟩, ⟨69, true, (251411/1000000)⟩, ⟨268, true, (113621/1000000)⟩, ⟨46, true, (190687/1000000)⟩, ⟨478, true, (202121/1000000)⟩, ⟨357, true, (162241/1000000)⟩, ⟨279, true, (193169/1000000)⟩, ⟨79, true, (141239/1000000)⟩, ⟨47, true, (33569/200000)⟩, ⟨457, true, (12741/100000)⟩, ⟨269, true, (201697/1000000)⟩, ⟨126, true, (89183/500000)⟩, ⟨26, true, (14559/100000)⟩, ⟨15, true, (124197/1000000)⟩, ⟨18, true, (84819/500000)⟩, ⟨14, true, (46599/250000)⟩, ⟨345, true, (14703/100000)⟩, ⟨248, true, (83867/500000)⟩, ⟨356, true, (423/2500)⟩, ⟨139, true, (40329/100000)⟩, ⟨247, true, (395363/1000000)⟩, ⟨25, true, (43433/100000)⟩, ⟨367, true, (108177/1000000)⟩, ⟨137, true, (81277/200000)⟩, ⟨37, true, (398791/1000000)⟩, ⟨17, true, (28887/250000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 57, 61, 62, 63, 64, 65, 66, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 141, [22], ⟨123, true, (2443/15625)⟩⟩, ⟨.polynomial 66, [3], ⟨134, false, (682071/1000000)⟩⟩, ⟨.polynomial 66, [8], ⟨145, false, (92967/200000)⟩⟩, ⟨.polynomial 67, [48], ⟨135, false, (85297/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 96, 36, 45, 22, 97, 92], ⟨368, true, (62207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 36, 100, 46, 49, 16, 25], ⟨146, true, (71557/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 37, 101, 47, 43, 55, 39], ⟨467, true, (216977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 38, 102, 48, 22, 17, 8], ⟨469, true, (113027/250000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (113027/250000)⟩, ⟨467, true, (216977/1000000)⟩, ⟨146, true, (71557/250000)⟩, ⟨368, true, (62207/500000)⟩, ⟨135, false, (85297/100000)⟩, ⟨145, false, (92967/200000)⟩, ⟨134, false, (682071/1000000)⟩, ⟨123, true, (2443/15625)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 39, 103, 49, 44, 43, 85], ⟨679, true, (120801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 56, 23, 38, 105, 57, 89], ⟨169, true, (27861/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 44, 107, 63, 52, 97], ⟨157, true, (48893/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 45, 108, 64, 107, 59, 91], ⟨179, true, (63159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [84, 7, 107, 41, 66, 64, 37], ⟨167, true, (197339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 5, 52, 105, 112, 57, 109], ⟨16, true, (23009/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [81, 6, 53, 106, 81], ⟨269, false, (1547/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [82, 7, 54, 107, 27, 98], ⟨456, true, (223737/1000000)⟩⟩]
def state68 : List Endpoint := [⟨456, true, (223737/1000000)⟩, ⟨269, false, (1547/5000)⟩, ⟨16, true, (23009/200000)⟩, ⟨167, true, (197339/1000000)⟩, ⟨179, true, (63159/500000)⟩, ⟨157, true, (48893/500000)⟩, ⟨169, true, (27861/125000)⟩, ⟨679, true, (120801/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 7,9, true⟩, [83, 8, 55, 108, 80, 97], ⟨679, false, (210527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [84, 9, 56, 109, 80, 18], ⟨689, false, (2341/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 12, 104, 46, 16], ⟨346, false, (302843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 13, 105, 47, 74, 16], ⟨456, false, (334801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 9, 72, 54, 120, 70, 119], ⟨27, true, (255621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 10, 73, 55, 76, 19], ⟨347, false, (6636/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [83, 9, 73, 108, 109, 56], ⟨356, true, (169429/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [84, 10, 74, 109, 21, 105], ⟨146, false, (407969/1000000)⟩⟩]
def state69 : List Endpoint := [⟨146, false, (407969/1000000)⟩, ⟨356, true, (169429/1000000)⟩, ⟨347, false, (6636/15625)⟩, ⟨27, true, (255621/1000000)⟩, ⟨456, false, (334801/1000000)⟩, ⟨346, false, (302843/1000000)⟩, ⟨689, false, (2341/5000)⟩, ⟨679, false, (210527/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 13, 106, 62, 56, 38, 10], ⟨67, true, (45119/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [83, 102, 106, 58, 69, 68, 121], ⟨17, true, (58717/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 103, 104, 52, 124, 44, 43], ⟨37, true, (406531/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 104, 105, 53, 114, 30, 75], ⟨137, true, (411851/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 105, 106, 54, 5, 23, 113], ⟨367, true, (108311/1000000)⟩⟩, ⟨.polynomial 0, [8, 126, 119], ⟨25, true, (441621/1000000)⟩⟩, ⟨.polynomial 142, [59, 125, 25], ⟨38, true, (324549/1000000)⟩⟩, ⟨.polynomial 70, [128, 6, 110], ⟨56, true, (91619/250000)⟩⟩]
def state70 : List Endpoint := [⟨56, true, (91619/250000)⟩, ⟨38, true, (324549/1000000)⟩, ⟨25, true, (441621/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨137, true, (411851/1000000)⟩, ⟨37, true, (406531/1000000)⟩, ⟨17, true, (58717/500000)⟩, ⟨67, true, (45119/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨56, true, (91619/250000)⟩, ⟨38, true, (324549/1000000)⟩, ⟨25, true, (441621/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨137, true, (411851/1000000)⟩, ⟨37, true, (406531/1000000)⟩, ⟨17, true, (58717/500000)⟩, ⟨146, false, (407969/1000000)⟩, ⟨347, false, (6636/15625)⟩, ⟨27, true, (255621/1000000)⟩, ⟨456, false, (334801/1000000)⟩, ⟨346, false, (302843/1000000)⟩, ⟨689, false, (2341/5000)⟩, ⟨679, false, (210527/1000000)⟩, ⟨456, true, (223737/1000000)⟩, ⟨269, false, (1547/5000)⟩, ⟨167, true, (197339/1000000)⟩, ⟨179, true, (63159/500000)⟩, ⟨157, true, (48893/500000)⟩, ⟨169, true, (27861/125000)⟩, ⟨679, true, (120801/1000000)⟩, ⟨469, true, (113027/250000)⟩, ⟨467, true, (216977/1000000)⟩, ⟨146, true, (71557/250000)⟩, ⟨368, true, (62207/500000)⟩, ⟨134, false, (682071/1000000)⟩, ⟨123, true, (2443/15625)⟩, ⟨468, true, (175731/1000000)⟩, ⟨489, true, (388121/1000000)⟩, ⟨349, true, (241371/500000)⟩, ⟨349, false, (783617/1000000)⟩, ⟨278, true, (96953/250000)⟩, ⟨128, true, (425843/1000000)⟩, ⟨469, false, (559811/1000000)⟩, ⟨239, true, (387697/1000000)⟩, ⟨49, true, (100521/250000)⟩, ⟨45, true, (77651/200000)⟩, ⟨379, true, (71663/500000)⟩, ⟨148, true, (320299/1000000)⟩, ⟨689, true, (73741/250000)⟩, ⟨568, true, (256739/1000000)⟩, ⟨168, true, (4183/31250)⟩, ⟨178, true, (123127/500000)⟩, ⟨29, true, (48931/250000)⟩, ⟨346, true, (20679/125000)⟩, ⟨69, true, (251411/1000000)⟩, ⟨46, true, (190687/1000000)⟩, ⟨357, true, (162241/1000000)⟩, ⟨47, true, (33569/200000)⟩, ⟨457, true, (12741/100000)⟩, ⟨269, true, (201697/1000000)⟩, ⟨126, true, (89183/500000)⟩, ⟨345, true, (14703/100000)⟩, ⟨248, true, (83867/500000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 36, 37, 39, 40, 41, 45, 47, 48, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64, 66, 69, 70, 71, 72, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [93, 88, 3], ⟨237, true, (294311/1000000)⟩⟩, ⟨.polynomial 2, [92, 91, 15], ⟨245, true, (409737/1000000)⟩⟩, ⟨.polynomial 114, [93, 53, 25], ⟨124, true, (278797/500000)⟩⟩, ⟨.polynomial 74, [94, 91, 25], ⟨247, true, (402977/1000000)⟩⟩, ⟨.polynomial 129, [95, 54, 25], ⟨249, true, (149361/200000)⟩⟩, ⟨.polynomial 77, [49, 90, 28], ⟨134, true, (27233/50000)⟩⟩, ⟨.polynomial 79, [91, 30, 47], ⟨138, true, (35127/100000)⟩⟩, ⟨.polynomial 80, [92, 91, 26], ⟨139, true, (51111/125000)⟩⟩]
def state71 : List Endpoint := [⟨139, true, (51111/125000)⟩, ⟨138, true, (35127/100000)⟩, ⟨134, true, (27233/50000)⟩, ⟨249, true, (149361/200000)⟩, ⟨247, true, (402977/1000000)⟩, ⟨124, true, (278797/500000)⟩, ⟨245, true, (409737/1000000)⟩, ⟨237, true, (294311/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [57, 89, 26], ⟨145, true, (79549/250000)⟩⟩, ⟨.polynomial 82, [90, 89, 26], ⟨149, true, (156159/500000)⟩⟩, ⟨.polynomial 83, [28, 88, 26], ⟨156, true, (621/1600)⟩⟩, ⟨.polynomial 84, [89, 88, 31], ⟨569, true, (306801/1000000)⟩⟩, ⟨.polynomial 8, [104, 7, 46, 65, 74], ⟨234, true, (7869/50000)⟩⟩, ⟨.polynomial 87, [65, 6, 100, 99, 38], ⟨358, true, (170347/1000000)⟩⟩, ⟨.polynomial 88, [101, 6, 43, 7, 39], ⟨389, true, (152183/500000)⟩⟩, ⟨.polynomial 89, [101, 18, 62, 100, 75], ⟨356, true, (169603/1000000)⟩⟩]
def state72 : List Endpoint := [⟨356, true, (169603/1000000)⟩, ⟨389, true, (152183/500000)⟩, ⟨358, true, (170347/1000000)⟩, ⟨234, true, (7869/50000)⟩, ⟨569, true, (306801/1000000)⟩, ⟨156, true, (621/1600)⟩, ⟨149, true, (156159/500000)⟩, ⟨145, true, (79549/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 90, [3, 99, 14, 103, 70], ⟨248, true, (172359/1000000)⟩⟩, ⟨.polynomial 123, [114, 100, 53, 3, 85], ⟨345, true, (151199/1000000)⟩⟩, ⟨.polynomial 116, [116, 22, 24, 44, 83], ⟨13, true, (3457/25000)⟩⟩, ⟨.polynomial 19, [117, 9, 114, 16, 83], ⟨14, true, (190693/1000000)⟩⟩, ⟨.polynomial 117, [118, 62, 26, 52, 85], ⟨18, true, (177929/1000000)⟩⟩, ⟨.polynomial 20, [2, 100, 116, 107, 80], ⟨15, true, (124801/1000000)⟩⟩, ⟨.polynomial 130, [68, 112, 22, 113, 32], ⟨26, true, (154767/1000000)⟩⟩, ⟨.polynomial 143, [114, 7, 113, 67, 33], ⟨236, true, (11633/125000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (11633/125000)⟩, ⟨26, true, (154767/1000000)⟩, ⟨15, true, (124801/1000000)⟩, ⟨18, true, (177929/1000000)⟩, ⟨14, true, (190693/1000000)⟩, ⟨13, true, (3457/25000)⟩, ⟨345, true, (151199/1000000)⟩, ⟨248, true, (172359/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 92, [115, 13, 114, 47, 34], ⟨126, true, (187319/1000000)⟩⟩, ⟨.polynomial 144, [116, 65, 115, 52, 35], ⟨268, true, (12013/100000)⟩⟩, ⟨.polynomial 93, [117, 14, 116, 47, 36], ⟨269, true, (210807/1000000)⟩⟩, ⟨.polynomial 93, [118, 15, 117, 48, 42], ⟨456, true, (114057/500000)⟩⟩, ⟨.polynomial 145, [113, 49, 112, 51, 39], ⟨169, true, (45347/200000)⟩⟩, ⟨.polynomial 94, [77, 118, 125, 25, 103], ⟨457, true, (130759/1000000)⟩⟩, ⟨.polynomial 95, [39, 111, 36, 26, 95], ⟨47, true, (173501/1000000)⟩⟩, ⟨.polynomial 132, [36, 111, 0, 68, 39], ⟨79, true, (36893/250000)⟩⟩]
def state74 : List Endpoint := [⟨79, true, (36893/250000)⟩, ⟨47, true, (173501/1000000)⟩, ⟨457, true, (130759/1000000)⟩, ⟨169, true, (45347/200000)⟩, ⟨456, true, (114057/500000)⟩, ⟨269, true, (210807/1000000)⟩, ⟨268, true, (12013/100000)⟩, ⟨126, true, (187319/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 124, [31, 112, 28, 69, 40], ⟨279, true, (5011/25000)⟩⟩, ⟨.polynomial 96, [32, 51, 122, 37, 98], ⟨357, true, (32741/200000)⟩⟩, ⟨.polynomial 21, [30, 110, 65, 114, 97], ⟨478, true, (103623/500000)⟩⟩, ⟨.polynomial 24, [78, 25, 130, 30, 105], ⟨129, true, (167461/1000000)⟩⟩, ⟨.polynomial 133, [62, 132, 40, 38, 35, 14, 108], ⟨127, true, (673/2500)⟩⟩, ⟨.polynomial 134, [62, 105, 30, 73, 124, 15, 134], ⟨148, false, (19881/31250)⟩⟩, ⟨.polynomial 28, [21, 83, 66, 15, 33, 132, 100], ⟨46, true, (50571/250000)⟩⟩, ⟨.polynomial 135, [0, 43, 61, 20, 8, 124, 64], ⟨67, true, (189789/1000000)⟩⟩]
def state75 : List Endpoint := [⟨67, true, (189789/1000000)⟩, ⟨46, true, (50571/250000)⟩, ⟨148, false, (19881/31250)⟩, ⟨127, true, (673/2500)⟩, ⟨129, true, (167461/1000000)⟩, ⟨478, true, (103623/500000)⟩, ⟨357, true, (32741/200000)⟩, ⟨279, true, (5011/25000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨67, true, (189789/1000000)⟩, ⟨46, true, (50571/250000)⟩, ⟨148, false, (19881/31250)⟩, ⟨127, true, (673/2500)⟩, ⟨129, true, (167461/1000000)⟩, ⟨478, true, (103623/500000)⟩, ⟨357, true, (32741/200000)⟩, ⟨279, true, (5011/25000)⟩, ⟨79, true, (36893/250000)⟩, ⟨47, true, (173501/1000000)⟩, ⟨457, true, (130759/1000000)⟩, ⟨169, true, (45347/200000)⟩, ⟨456, true, (114057/500000)⟩, ⟨269, true, (210807/1000000)⟩, ⟨268, true, (12013/100000)⟩, ⟨126, true, (187319/1000000)⟩, ⟨236, true, (11633/125000)⟩, ⟨26, true, (154767/1000000)⟩, ⟨15, true, (124801/1000000)⟩, ⟨18, true, (177929/1000000)⟩, ⟨14, true, (190693/1000000)⟩, ⟨13, true, (3457/25000)⟩, ⟨345, true, (151199/1000000)⟩, ⟨248, true, (172359/1000000)⟩, ⟨356, true, (169603/1000000)⟩, ⟨389, true, (152183/500000)⟩, ⟨358, true, (170347/1000000)⟩, ⟨145, true, (79549/250000)⟩, ⟨139, true, (51111/125000)⟩, ⟨138, true, (35127/100000)⟩, ⟨134, true, (27233/50000)⟩, ⟨249, true, (149361/200000)⟩, ⟨247, true, (402977/1000000)⟩, ⟨38, true, (324549/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨137, true, (411851/1000000)⟩, ⟨17, true, (58717/500000)⟩, ⟨146, false, (407969/1000000)⟩, ⟨27, true, (255621/1000000)⟩, ⟨346, false, (302843/1000000)⟩, ⟨689, false, (2341/5000)⟩, ⟨679, false, (210527/1000000)⟩, ⟨167, true, (197339/1000000)⟩, ⟨179, true, (63159/500000)⟩, ⟨157, true, (48893/500000)⟩, ⟨469, true, (113027/250000)⟩, ⟨467, true, (216977/1000000)⟩, ⟨146, true, (71557/250000)⟩, ⟨368, true, (62207/500000)⟩, ⟨134, false, (682071/1000000)⟩, ⟨468, true, (175731/1000000)⟩, ⟨489, true, (388121/1000000)⟩, ⟨349, false, (783617/1000000)⟩, ⟨469, false, (559811/1000000)⟩, ⟨49, true, (100521/250000)⟩, ⟨148, true, (320299/1000000)⟩, ⟨689, true, (73741/250000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨379, false, (291047850831/1000000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 41, 43, 44, 46, 47, 49, 51, 52, 53, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 70, 73, 75, 78, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 118, [1, 28, 45, 21, 54, 88, 49], ⟨69, true, (267747/1000000)⟩⟩, ⟨.polynomial 126, [101, 35, 37, 17, 39, 89, 69], ⟨36, true, (109267/1000000)⟩⟩, ⟨.polynomial 99, [25, 89, 53, 18, 33, 50, 67], ⟨346, true, (169761/1000000)⟩⟩, ⟨.polynomial 100, [103, 48, 7, 4, 100, 97, 40], ⟨29, true, (103647/500000)⟩⟩, ⟨.polynomial 146, [103, 9, 30, 13, 37, 14, 75], ⟨347, true, (24971/100000)⟩⟩, ⟨.polynomial 136, [55, 85, 61, 15, 56, 86, 58], ⟨578, true, (20321/125000)⟩⟩, ⟨.polynomial 101, [96, 49, 57, 41, 31, 90, 58], ⟨178, true, (255101/1000000)⟩⟩, ⟨.polynomial 127, [62, 41, 36, 53, 97, 49, 56], ⟨678, true, (189513/1000000)⟩⟩]
def state76 : List Endpoint := [⟨678, true, (189513/1000000)⟩, ⟨178, true, (255101/1000000)⟩, ⟨578, true, (20321/125000)⟩, ⟨347, true, (24971/100000)⟩, ⟨29, true, (103647/500000)⟩, ⟨346, true, (169761/1000000)⟩, ⟨36, true, (109267/1000000)⟩, ⟨69, true, (267747/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 137, [108, 0, 11, 104, 44, 22, 85], ⟨168, true, (69913/500000)⟩⟩, ⟨.polynomial 104, [31, 0, 36, 57, 98, 59, 58], ⟨568, true, (267841/1000000)⟩⟩, ⟨.polynomial 138, [100, 23, 33, 97, 105, 55, 50], ⟨234, true, (165913/1000000)⟩⟩, ⟨.polynomial 105, [66, 98, 40, 56, 101, 22, 60], ⟨689, true, (12297/40000)⟩⟩, ⟨.polynomial 46, [42, 91, 41, 95, 102, 55, 73], ⟨148, true, (81661/250000)⟩⟩, ⟨.polynomial 46, [43, 92, 42, 96, 103, 56, 15], ⟨379, true, (74717/500000)⟩⟩, ⟨.polynomial 48, [31, 15, 108], ⟨24, true, (450051/1000000)⟩⟩, ⟨.polynomial 147, [32, 111, 29], ⟨28, true, (367897/1000000)⟩⟩]
def state77 : List Endpoint := [⟨28, true, (367897/1000000)⟩, ⟨24, true, (450051/1000000)⟩, ⟨379, true, (74717/500000)⟩, ⟨148, true, (81661/250000)⟩, ⟨689, true, (12297/40000)⟩, ⟨234, true, (165913/1000000)⟩, ⟨568, true, (267841/1000000)⟩, ⟨168, true, (69913/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 148, [14, 17, 13], ⟨34, true, (15041/31250)⟩⟩, ⟨.polynomial 50, [15, 17, 51], ⟨37, true, (407367/1000000)⟩⟩, ⟨.polynomial 106, [16, 114, 66], ⟨38, true, (326681/1000000)⟩⟩, ⟨.polynomial 51, [17, 18, 106], ⟨39, true, (235007/500000)⟩⟩, ⟨.polynomial 52, [29, 118, 30], ⟨45, true, (19863/50000)⟩⟩, ⟨.polynomial 53, [30, 29, 104], ⟨49, true, (414073/1000000)⟩⟩, ⟨.polynomial 54, [120, 22, 103], ⟨56, true, (375789/1000000)⟩⟩, ⟨.polynomial 107, [39, 36, 110], ⟨239, true, (396871/1000000)⟩⟩]
def state78 : List Endpoint := [⟨239, true, (396871/1000000)⟩, ⟨56, true, (375789/1000000)⟩, ⟨49, true, (414073/1000000)⟩, ⟨45, true, (19863/50000)⟩, ⟨39, true, (235007/500000)⟩, ⟨38, true, (326681/1000000)⟩, ⟨37, true, (407367/1000000)⟩, ⟨34, true, (15041/31250)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 56, [118, 117, 36], ⟨245, true, (207057/500000)⟩⟩, ⟨.polynomial 120, [119, 40, 72], ⟨124, true, (566547/1000000)⟩⟩, ⟨.polynomial 121, [120, 39, 71], ⟨249, true, (151183/200000)⟩⟩, ⟨.polynomial 121, [121, 96, 40], ⟨469, false, (550701/1000000)⟩⟩, ⟨.polynomial 110, [42, 41, 16], ⟨289, true, (319181/500000)⟩⟩, ⟨.polynomial 111, [26, 117, 76], ⟨134, true, (548989/1000000)⟩⟩, ⟨.polynomial 139, [69, 117, 2], ⟨349, false, (23767/31250)⟩⟩, ⟨.polynomial 59, [26, 17, 114], ⟨349, true, (30759/62500)⟩⟩]
def state79 : List Endpoint := [⟨349, true, (30759/62500)⟩, ⟨349, false, (23767/31250)⟩, ⟨134, true, (548989/1000000)⟩, ⟨289, true, (319181/500000)⟩, ⟨469, false, (550701/1000000)⟩, ⟨249, true, (151183/200000)⟩, ⟨124, true, (566547/1000000)⟩, ⟨245, true, (207057/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨349, true, (30759/62500)⟩, ⟨349, false, (23767/31250)⟩, ⟨134, true, (548989/1000000)⟩, ⟨289, true, (319181/500000)⟩, ⟨469, false, (550701/1000000)⟩, ⟨249, true, (151183/200000)⟩, ⟨124, true, (566547/1000000)⟩, ⟨245, true, (207057/500000)⟩, ⟨239, true, (396871/1000000)⟩, ⟨56, true, (375789/1000000)⟩, ⟨49, true, (414073/1000000)⟩, ⟨45, true, (19863/50000)⟩, ⟨39, true, (235007/500000)⟩, ⟨38, true, (326681/1000000)⟩, ⟨37, true, (407367/1000000)⟩, ⟨34, true, (15041/31250)⟩, ⟨28, true, (367897/1000000)⟩, ⟨24, true, (450051/1000000)⟩, ⟨379, true, (74717/500000)⟩, ⟨148, true, (81661/250000)⟩, ⟨689, true, (12297/40000)⟩, ⟨234, true, (165913/1000000)⟩, ⟨568, true, (267841/1000000)⟩, ⟨168, true, (69913/500000)⟩, ⟨178, true, (255101/1000000)⟩, ⟨578, true, (20321/125000)⟩, ⟨29, true, (103647/500000)⟩, ⟨346, true, (169761/1000000)⟩, ⟨36, true, (109267/1000000)⟩, ⟨69, true, (267747/1000000)⟩, ⟨46, true, (50571/250000)⟩, ⟨148, false, (19881/31250)⟩, ⟨478, true, (103623/500000)⟩, ⟨357, true, (32741/200000)⟩, ⟨279, true, (5011/25000)⟩, ⟨79, true, (36893/250000)⟩, ⟨47, true, (173501/1000000)⟩, ⟨457, true, (130759/1000000)⟩, ⟨169, true, (45347/200000)⟩, ⟨269, true, (210807/1000000)⟩, ⟨268, true, (12013/100000)⟩, ⟨126, true, (187319/1000000)⟩, ⟨236, true, (11633/125000)⟩, ⟨26, true, (154767/1000000)⟩, ⟨15, true, (124801/1000000)⟩, ⟨18, true, (177929/1000000)⟩, ⟨14, true, (190693/1000000)⟩, ⟨345, true, (151199/1000000)⟩, ⟨356, true, (169603/1000000)⟩, ⟨247, true, (402977/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨137, true, (411851/1000000)⟩, ⟨17, true, (58717/500000)⟩, ⟨679, false, (210527/1000000)⟩, ⟨157, true, (48893/500000)⟩, ⟨368, true, (62207/500000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨489, false, (161794428023/250000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨348, false, (85128051657/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨279, false, (17743/50000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 64, 66, 67, 68, 73, 76, 80, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 62, [86, 55, 23], ⟨138, true, (8931/25000)⟩⟩, ⟨.polynomial 63, [87, 86, 39], ⟨139, true, (82547/200000)⟩⟩, ⟨.polynomial 112, [39, 84, 56], ⟨145, true, (64309/200000)⟩⟩, ⟨.polynomial 64, [35, 84, 80], ⟨489, true, (196623/500000)⟩⟩, ⟨.polynomial 149, [57, 24, 81], ⟨678, true, (94949/500000)⟩⟩, ⟨.polynomial 140, [1, 9], ⟨468, true, (181553/1000000)⟩⟩, ⟨.polynomial 141, [27], ⟨123, true, (165913/1000000)⟩⟩, ⟨.polynomial 66, [4], ⟨134, false, (135691/200000)⟩⟩]
def state80 : List Endpoint := [⟨134, false, (135691/200000)⟩, ⟨123, true, (165913/1000000)⟩, ⟨468, true, (181553/1000000)⟩, ⟨678, true, (94949/500000)⟩, ⟨489, true, (196623/500000)⟩, ⟨145, true, (64309/200000)⟩, ⟨139, true, (82547/200000)⟩, ⟨138, true, (8931/25000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 66, [10], ⟨145, false, (451011/1000000)⟩⟩, ⟨.polynomial 67, [56], ⟨135, false, (848801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 102, 40, 53, 23, 103, 98], ⟨368, true, (3899/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 51, 105, 54, 57, 17, 30], ⟨146, true, (147951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 52, 106, 55, 48, 61, 44], ⟨467, true, (55853/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 53, 107, 56, 23, 18, 9], ⟨469, true, (461319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [88, 54, 108, 57, 49, 48, 91], ⟨679, true, (124091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 63, 24, 43, 110, 13, 95], ⟨169, true, (231729/1000000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (231729/1000000)⟩, ⟨679, true, (124091/1000000)⟩, ⟨469, true, (461319/1000000)⟩, ⟨467, true, (55853/250000)⟩, ⟨146, true, (147951/500000)⟩, ⟨368, true, (3899/31250)⟩, ⟨135, false, (848801/1000000)⟩, ⟨145, false, (451011/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 49, 112, 30, 60, 103], ⟨157, true, (9811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 50, 113, 31, 112, 15, 97], ⟨179, true, (31833/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [90, 7, 112, 46, 70, 69, 42], ⟨167, true, (5049/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [86, 5, 58, 111, 26, 102], ⟨456, true, (233687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 7,9, true⟩, [87, 6, 59, 112, 84, 101], ⟨679, false, (25719/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [88, 7, 60, 113, 84, 17], ⟨689, false, (56711/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [89, 103, 56, 71, 43, 22], ⟨347, true, (250147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [90, 104, 57, 72, 31, 24], ⟨379, false, (275913/1000000)⟩⟩]
def state82 : List Endpoint := [⟨379, false, (275913/1000000)⟩, ⟨347, true, (250147/1000000)⟩, ⟨689, false, (56711/125000)⟩, ⟨679, false, (25719/125000)⟩, ⟨456, true, (233687/1000000)⟩, ⟨167, true, (5049/25000)⟩, ⟨179, true, (31833/250000)⟩, ⟨157, true, (9811/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 12, 110, 51, 16], ⟨346, false, (289553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 13, 111, 52, 72, 15], ⟨356, false, (42691/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 14, 112, 53, 82, 17], ⟨456, false, (325943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [19, 15, 113, 54, 89, 58], ⟨468, false, (105007/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [18, 11, 79, 61, 84, 20], ⟨347, false, (209657/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [90, 10, 79, 115, 102, 73, 99], ⟨56, false, (271693/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [91, 11, 80, 116, 22, 112], ⟨146, false, (405549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [90, 108, 112, 63, 48, 47, 57], ⟨27, true, (265257/1000000)⟩⟩]
def state83 : List Endpoint := [⟨27, true, (265257/1000000)⟩, ⟨146, false, (405549/1000000)⟩, ⟨56, false, (271693/500000)⟩, ⟨347, false, (209657/500000)⟩, ⟨468, false, (105007/250000)⟩, ⟨456, false, (325943/1000000)⟩, ⟨356, false, (42691/125000)⟩, ⟨346, false, (289553/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [91, 109, 113, 64, 78, 77, 127], ⟨17, true, (59621/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [92, 110, 114, 65, 60, 22, 118], ⟨367, true, (21719/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [92, 111, 112, 59, 131, 47, 46], ⟨37, true, (207203/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [93, 112, 113, 60, 122, 34, 33], ⟨137, true, (209413/500000)⟩⟩, ⟨.polynomial 0, [4, 132, 126], ⟨25, true, (451257/1000000)⟩⟩, ⟨.polynomial 72, [79, 126, 3], ⟨237, true, (294659/1000000)⟩⟩, ⟨.polynomial 2, [130, 129, 18], ⟨245, true, (419687/1000000)⟩⟩, ⟨.polynomial 114, [131, 80, 27], ⟨124, true, (576221/1000000)⟩⟩]
def state84 : List Endpoint := [⟨124, true, (576221/1000000)⟩, ⟨245, true, (419687/1000000)⟩, ⟨237, true, (294659/1000000)⟩, ⟨25, true, (451257/1000000)⟩, ⟨137, true, (209413/500000)⟩, ⟨37, true, (207203/500000)⟩, ⟨367, true, (21719/200000)⟩, ⟨17, true, (59621/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨124, true, (576221/1000000)⟩, ⟨245, true, (419687/1000000)⟩, ⟨237, true, (294659/1000000)⟩, ⟨25, true, (451257/1000000)⟩, ⟨137, true, (209413/500000)⟩, ⟨37, true, (207203/500000)⟩, ⟨367, true, (21719/200000)⟩, ⟨17, true, (59621/500000)⟩, ⟨27, true, (265257/1000000)⟩, ⟨146, false, (405549/1000000)⟩, ⟨56, false, (271693/500000)⟩, ⟨347, false, (209657/500000)⟩, ⟨468, false, (105007/250000)⟩, ⟨456, false, (325943/1000000)⟩, ⟨356, false, (42691/125000)⟩, ⟨346, false, (289553/1000000)⟩, ⟨379, false, (275913/1000000)⟩, ⟨347, true, (250147/1000000)⟩, ⟨689, false, (56711/125000)⟩, ⟨679, false, (25719/125000)⟩, ⟨167, true, (5049/25000)⟩, ⟨179, true, (31833/250000)⟩, ⟨157, true, (9811/100000)⟩, ⟨169, true, (231729/1000000)⟩, ⟨679, true, (124091/1000000)⟩, ⟨469, true, (461319/1000000)⟩, ⟨467, true, (55853/250000)⟩, ⟨146, true, (147951/500000)⟩, ⟨368, true, (3899/31250)⟩, ⟨134, false, (135691/200000)⟩, ⟨123, true, (165913/1000000)⟩, ⟨468, true, (181553/1000000)⟩, ⟨678, true, (94949/500000)⟩, ⟨489, true, (196623/500000)⟩, ⟨349, false, (23767/31250)⟩, ⟨289, true, (319181/500000)⟩, ⟨469, false, (550701/1000000)⟩, ⟨239, true, (396871/1000000)⟩, ⟨56, true, (375789/1000000)⟩, ⟨49, true, (414073/1000000)⟩, ⟨45, true, (19863/50000)⟩, ⟨34, true, (15041/31250)⟩, ⟨379, true, (74717/500000)⟩, ⟨689, true, (12297/40000)⟩, ⟨234, true, (165913/1000000)⟩, ⟨568, true, (267841/1000000)⟩, ⟨168, true, (69913/500000)⟩, ⟨29, true, (103647/500000)⟩, ⟨346, true, (169761/1000000)⟩, ⟨69, true, (267747/1000000)⟩, ⟨46, true, (50571/250000)⟩, ⟨357, true, (32741/200000)⟩, ⟨47, true, (173501/1000000)⟩, ⟨457, true, (130759/1000000)⟩, ⟨269, true, (210807/1000000)⟩, ⟨268, true, (12013/100000)⟩, ⟨345, true, (151199/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨139, false, (38762525269/62500000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨49, false, (19494182471/25000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 41, 43, 44, 48, 49, 50, 51, 55, 58, 60, 61, 62, 63, 66, 67, 69, 70, 73, 76, 77, 79, 80, 87, 96, 97, 98, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 74, [90, 87, 26], ⟨247, true, (102353/250000)⟩⟩, ⟨.polynomial 129, [91, 55, 26], ⟨249, true, (382563/500000)⟩⟩, ⟨.polynomial 150, [67, 1, 81], ⟨279, false, (11003/31250)⟩⟩, ⟨.polynomial 75, [90, 58, 35], ⟨278, true, (100757/250000)⟩⟩, ⟨.polynomial 77, [52, 88, 31], ⟨134, true, (558663/1000000)⟩⟩, ⟨.polynomial 4, [22, 47, 84], ⟨349, true, (492581/1000000)⟩⟩, ⟨.polynomial 79, [90, 34, 52], ⟨138, true, (178797/500000)⟩⟩, ⟨.polynomial 80, [91, 90, 30], ⟨139, true, (417729/1000000)⟩⟩]
def state85 : List Endpoint := [⟨139, true, (417729/1000000)⟩, ⟨138, true, (178797/500000)⟩, ⟨349, true, (492581/1000000)⟩, ⟨134, true, (558663/1000000)⟩, ⟨278, true, (100757/250000)⟩, ⟨279, false, (11003/31250)⟩, ⟨249, true, (382563/500000)⟩, ⟨247, true, (102353/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 81, [61, 88, 30], ⟨145, true, (321869/1000000)⟩⟩, ⟨.polynomial 82, [89, 88, 30], ⟨149, true, (78333/250000)⟩⟩, ⟨.polynomial 83, [32, 87, 30], ⟨156, true, (39307/100000)⟩⟩, ⟨.polynomial 84, [88, 87, 35], ⟨569, true, (310091/1000000)⟩⟩, ⟨.polynomial 87, [68, 5, 98, 97, 41], ⟨358, true, (174823/1000000)⟩⟩, ⟨.polynomial 88, [99, 5, 7, 6, 42], ⟨389, true, (63377/200000)⟩⟩, ⟨.polynomial 89, [99, 20, 65, 98, 75], ⟨356, true, (17023/100000)⟩⟩, ⟨.polynomial 151, [56, 48, 54, 101, 49], ⟨48, true, (299499/1000000)⟩⟩]
def state86 : List Endpoint := [⟨48, true, (299499/1000000)⟩, ⟨356, true, (17023/100000)⟩, ⟨389, true, (63377/200000)⟩, ⟨358, true, (174823/1000000)⟩, ⟨569, true, (310091/1000000)⟩, ⟨156, true, (39307/100000)⟩, ⟨149, true, (78333/250000)⟩, ⟨145, true, (321869/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 15, [60, 49, 14, 102, 50], ⟨248, true, (179347/1000000)⟩⟩, ⟨.polynomial 115, [82, 30, 107, 98, 42], ⟨245, false, (585001/1000000)⟩⟩, ⟨.polynomial 152, [18, 51, 1, 8, 83], ⟨148, true, (330941/1000000)⟩⟩, ⟨.polynomial 123, [114, 101, 59, 6, 86], ⟨345, true, (155031/1000000)⟩⟩, ⟨.polynomial 116, [116, 24, 27, 50, 84], ⟨13, true, (28667/200000)⟩⟩, ⟨.polynomial 19, [117, 11, 114, 21, 84], ⟨14, true, (194999/1000000)⟩⟩, ⟨.polynomial 20, [1, 100, 115, 107, 82], ⟨15, true, (125559/1000000)⟩⟩, ⟨.polynomial 130, [73, 112, 61, 113, 36], ⟨26, true, (164939/1000000)⟩⟩]
def state87 : List Endpoint := [⟨26, true, (164939/1000000)⟩, ⟨15, true, (125559/1000000)⟩, ⟨14, true, (194999/1000000)⟩, ⟨13, true, (28667/200000)⟩, ⟨345, true, (155031/1000000)⟩, ⟨148, true, (330941/1000000)⟩, ⟨245, false, (585001/1000000)⟩, ⟨248, true, (179347/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 143, [114, 9, 113, 72, 37], ⟨236, true, (6063/62500)⟩⟩, ⟨.polynomial 92, [115, 14, 114, 52, 38], ⟨126, true, (196581/1000000)⟩⟩, ⟨.polynomial 144, [116, 71, 115, 57, 39], ⟨268, true, (128223/1000000)⟩⟩, ⟨.polynomial 93, [117, 15, 116, 52, 40], ⟨269, true, (220103/1000000)⟩⟩, ⟨.polynomial 145, [112, 53, 111, 55, 43], ⟨169, true, (243207/1000000)⟩⟩, ⟨.polynomial 94, [81, 117, 123, 28, 102], ⟨457, true, (133529/1000000)⟩⟩, ⟨.polynomial 95, [38, 110, 37, 29, 94], ⟨47, true, (179339/1000000)⟩⟩, ⟨.polynomial 132, [36, 110, 0, 73, 42], ⟨79, true, (155823/1000000)⟩⟩]
def state88 : List Endpoint := [⟨79, true, (155823/1000000)⟩, ⟨47, true, (179339/1000000)⟩, ⟨457, true, (133529/1000000)⟩, ⟨169, true, (243207/1000000)⟩, ⟨269, true, (220103/1000000)⟩, ⟨268, true, (128223/1000000)⟩, ⟨126, true, (196581/1000000)⟩, ⟨236, true, (6063/62500)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 96, [34, 54, 120, 36, 96], ⟨357, true, (41401/250000)⟩⟩, ⟨.polynomial 21, [32, 108, 29, 112, 30], ⟨478, true, (214591/1000000)⟩⟩, ⟨.polynomial 24, [81, 24, 127, 32, 103], ⟨129, true, (3491/20000)⟩⟩, ⟨.polynomial 133, [65, 129, 39, 38, 37, 12, 106], ⟨127, true, (8711/31250)⟩⟩, ⟨.polynomial 134, [65, 103, 29, 76, 122, 13, 131], ⟨148, false, (623409/1000000)⟩⟩, ⟨.polynomial 28, [20, 86, 70, 13, 35, 129, 99], ⟨46, true, (53843/250000)⟩⟩, ⟨.polynomial 135, [0, 42, 64, 17, 7, 122, 67], ⟨67, true, (3199/15625)⟩⟩, ⟨.polynomial 118, [1, 31, 64, 18, 78, 123, 68], ⟨69, true, (143413/500000)⟩⟩]
def state89 : List Endpoint := [⟨69, true, (143413/500000)⟩, ⟨67, true, (3199/15625)⟩, ⟨46, true, (53843/250000)⟩, ⟨148, false, (623409/1000000)⟩, ⟨127, true, (8711/31250)⟩, ⟨129, true, (3491/20000)⟩, ⟨478, true, (214591/1000000)⟩, ⟨357, true, (41401/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨69, true, (143413/500000)⟩, ⟨67, true, (3199/15625)⟩, ⟨46, true, (53843/250000)⟩, ⟨148, false, (623409/1000000)⟩, ⟨127, true, (8711/31250)⟩, ⟨129, true, (3491/20000)⟩, ⟨478, true, (214591/1000000)⟩, ⟨357, true, (41401/250000)⟩, ⟨79, true, (155823/1000000)⟩, ⟨47, true, (179339/1000000)⟩, ⟨457, true, (133529/1000000)⟩, ⟨169, true, (243207/1000000)⟩, ⟨269, true, (220103/1000000)⟩, ⟨268, true, (128223/1000000)⟩, ⟨126, true, (196581/1000000)⟩, ⟨236, true, (6063/62500)⟩, ⟨26, true, (164939/1000000)⟩, ⟨15, true, (125559/1000000)⟩, ⟨14, true, (194999/1000000)⟩, ⟨13, true, (28667/200000)⟩, ⟨345, true, (155031/1000000)⟩, ⟨148, true, (330941/1000000)⟩, ⟨245, false, (585001/1000000)⟩, ⟨248, true, (179347/1000000)⟩, ⟨48, true, (299499/1000000)⟩, ⟨356, true, (17023/100000)⟩, ⟨389, true, (63377/200000)⟩, ⟨145, true, (321869/1000000)⟩, ⟨139, true, (417729/1000000)⟩, ⟨138, true, (178797/500000)⟩, ⟨134, true, (558663/1000000)⟩, ⟨279, false, (11003/31250)⟩, ⟨249, true, (382563/500000)⟩, ⟨247, true, (102353/250000)⟩, ⟨245, true, (419687/1000000)⟩, ⟨25, true, (451257/1000000)⟩, ⟨137, true, (209413/500000)⟩, ⟨367, true, (21719/200000)⟩, ⟨17, true, (59621/500000)⟩, ⟨27, true, (265257/1000000)⟩, ⟨146, false, (405549/1000000)⟩, ⟨56, false, (271693/500000)⟩, ⟨468, false, (105007/250000)⟩, ⟨456, false, (325943/1000000)⟩, ⟨356, false, (42691/125000)⟩, ⟨346, false, (289553/1000000)⟩, ⟨379, false, (275913/1000000)⟩, ⟨689, false, (56711/125000)⟩, ⟨679, false, (25719/125000)⟩, ⟨167, true, (5049/25000)⟩, ⟨179, true, (31833/250000)⟩, ⟨157, true, (9811/100000)⟩, ⟨679, true, (124091/1000000)⟩, ⟨469, true, (461319/1000000)⟩, ⟨467, true, (55853/250000)⟩, ⟨146, true, (147951/500000)⟩, ⟨368, true, (3899/31250)⟩, ⟨134, false, (135691/200000)⟩, ⟨468, true, (181553/1000000)⟩, ⟨489, true, (196623/500000)⟩, ⟨349, false, (23767/31250)⟩, ⟨289, true, (319181/500000)⟩, ⟨469, false, (550701/1000000)⟩, ⟨239, true, (396871/1000000)⟩, ⟨49, true, (414073/1000000)⟩, ⟨689, true, (12297/40000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 32, 33, 35, 37, 38, 39, 41, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 79, 83, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 153, [24, 28, 59, 19, 64, 29, 57], ⟨89, true, (485729/1000000)⟩⟩, ⟨.polynomial 126, [103, 38, 39, 16, 40, 91, 73], ⟨36, true, (113077/1000000)⟩⟩, ⟨.polynomial 99, [25, 91, 61, 17, 34, 58, 72], ⟨346, true, (175879/1000000)⟩⟩, ⟨.polynomial 100, [105, 56, 8, 5, 102, 99, 43], ⟨29, true, (54953/250000)⟩⟩, ⟨.polynomial 154, [101, 90, 30, 37, 67, 10, 74], ⟨347, true, (261613/1000000)⟩⟩, ⟨.polynomial 136, [63, 88, 70, 15, 64, 89, 67], ⟨578, true, (171611/1000000)⟩⟩, ⟨.polynomial 101, [98, 56, 65, 42, 32, 93, 66], ⟨178, true, (67719/250000)⟩⟩, ⟨.polynomial 127, [28, 44, 36, 61, 99, 56, 64], ⟨678, true, (198409/1000000)⟩⟩]
def state90 : List Endpoint := [⟨678, true, (198409/1000000)⟩, ⟨178, true, (67719/250000)⟩, ⟨578, true, (171611/1000000)⟩, ⟨347, true, (261613/1000000)⟩, ⟨29, true, (54953/250000)⟩, ⟨346, true, (175879/1000000)⟩, ⟨36, true, (113077/1000000)⟩, ⟨89, true, (485729/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 137, [110, 0, 12, 106, 46, 21, 88], ⟨168, true, (36741/250000)⟩⟩, ⟨.polynomial 104, [29, 0, 36, 65, 100, 67, 66], ⟨568, true, (139243/500000)⟩⟩, ⟨.polynomial 138, [102, 22, 33, 99, 107, 63, 57], ⟨234, true, (88223/500000)⟩⟩, ⟨.polynomial 105, [32, 100, 40, 64, 103, 22, 68], ⟨689, true, (321849/1000000)⟩⟩, ⟨.polynomial 155, [46, 64, 107, 98, 108, 95, 55], ⟨279, true, (212851/1000000)⟩⟩, ⟨.polynomial 46, [43, 95, 42, 99, 105, 63, 59], ⟨148, true, (175877/500000)⟩⟩, ⟨.polynomial 46, [44, 96, 43, 100, 106, 64, 17], ⟨379, true, (77841/500000)⟩⟩, ⟨.polynomial 156, [50, 97, 109, 14, 115, 76, 95], ⟨589, true, (90217/250000)⟩⟩]
def state91 : List Endpoint := [⟨589, true, (90217/250000)⟩, ⟨379, true, (77841/500000)⟩, ⟨148, true, (175877/500000)⟩, ⟨279, true, (212851/1000000)⟩, ⟨689, true, (321849/1000000)⟩, ⟨234, true, (88223/500000)⟩, ⟨568, true, (139243/500000)⟩, ⟨168, true, (36741/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨589, true, (90217/250000)⟩, ⟨379, true, (77841/500000)⟩, ⟨148, true, (175877/500000)⟩, ⟨279, true, (212851/1000000)⟩, ⟨689, true, (321849/1000000)⟩, ⟨234, true, (88223/500000)⟩, ⟨568, true, (139243/500000)⟩, ⟨168, true, (36741/250000)⟩, ⟨178, true, (67719/250000)⟩, ⟨578, true, (171611/1000000)⟩, ⟨347, true, (261613/1000000)⟩, ⟨29, true, (54953/250000)⟩, ⟨346, true, (175879/1000000)⟩, ⟨36, true, (113077/1000000)⟩, ⟨69, true, (143413/500000)⟩, ⟨67, true, (3199/15625)⟩, ⟨46, true, (53843/250000)⟩, ⟨478, true, (214591/1000000)⟩, ⟨357, true, (41401/250000)⟩, ⟨79, true, (155823/1000000)⟩, ⟨47, true, (179339/1000000)⟩, ⟨457, true, (133529/1000000)⟩, ⟨169, true, (243207/1000000)⟩, ⟨269, true, (220103/1000000)⟩, ⟨268, true, (128223/1000000)⟩, ⟨126, true, (196581/1000000)⟩, ⟨236, true, (6063/62500)⟩, ⟨26, true, (164939/1000000)⟩, ⟨15, true, (125559/1000000)⟩, ⟨14, true, (194999/1000000)⟩, ⟨245, false, (585001/1000000)⟩, ⟨356, true, (17023/100000)⟩, ⟨279, false, (11003/31250)⟩, ⟨247, true, (102353/250000)⟩, ⟨245, true, (419687/1000000)⟩, ⟨137, true, (209413/500000)⟩, ⟨367, true, (21719/200000)⟩, ⟨17, true, (59621/500000)⟩, ⟨56, false, (271693/500000)⟩, ⟨468, false, (105007/250000)⟩, ⟨356, false, (42691/125000)⟩, ⟨346, false, (289553/1000000)⟩, ⟨679, false, (25719/125000)⟩, ⟨157, true, (9811/100000)⟩, ⟨469, true, (461319/1000000)⟩, ⟨146, true, (147951/500000)⟩, ⟨368, true, (3899/31250)⟩, ⟨489, true, (196623/500000)⟩, ⟨345, false, (153/500)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨38, false, (31368477141/62500000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 41, 47, 49, 50, 52, 53, 54, 57, 58, 60, 61, 64, 67, 69, 71, 72, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 157, [34, 4, 77, 47, 78, 0, 52], ⟨456, true, (60037/250000)⟩⟩, ⟨.polynomial 48, [28, 17, 79], ⟨24, true, (473311/1000000)⟩⟩, ⟨.polynomial 147, [29, 82, 26], ⟨28, true, (193081/500000)⟩⟩, ⟨.polynomial 148, [16, 19, 15], ⟨34, true, (63041/125000)⟩⟩, ⟨.polynomial 158, [64, 86, 22], ⟨37, false, (607489/1000000)⟩⟩, ⟨.polynomial 50, [18, 20, 41], ⟨37, true, (53301/125000)⟩⟩, ⟨.polynomial 106, [19, 86, 52], ⟨38, true, (66169/200000)⟩⟩, ⟨.polynomial 52, [27, 89, 28], ⟨45, true, (101467/250000)⟩⟩]
def state92 : List Endpoint := [⟨45, true, (101467/250000)⟩, ⟨38, true, (66169/200000)⟩, ⟨37, true, (53301/125000)⟩, ⟨37, false, (607489/1000000)⟩, ⟨34, true, (63041/125000)⟩, ⟨28, true, (193081/500000)⟩, ⟨24, true, (473311/1000000)⟩, ⟨456, true, (60037/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 53, [28, 27, 76], ⟨49, true, (214081/500000)⟩⟩, ⟨.polynomial 54, [91, 24, 75], ⟨56, true, (24421/62500)⟩⟩, ⟨.polynomial 107, [36, 33, 81], ⟨239, true, (410111/1000000)⟩⟩, ⟨.polynomial 56, [89, 88, 10], ⟨245, true, (106537/250000)⟩⟩, ⟨.polynomial 120, [90, 37, 57], ⟨124, true, (585483/1000000)⟩⟩, ⟨.polynomial 121, [91, 36, 57], ⟨249, true, (387211/500000)⟩⟩, ⟨.polynomial 121, [92, 69, 37], ⟨469, false, (108281/200000)⟩⟩, ⟨.polynomial 109, [40, 39, 22], ⟨128, true, (58971/125000)⟩⟩]
def state93 : List Endpoint := [⟨128, true, (58971/125000)⟩, ⟨469, false, (108281/200000)⟩, ⟨249, true, (387211/500000)⟩, ⟨124, true, (585483/1000000)⟩, ⟨245, true, (106537/250000)⟩, ⟨239, true, (410111/1000000)⟩, ⟨56, true, (24421/62500)⟩, ⟨49, true, (214081/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 110, [40, 39, 20], ⟨289, true, (26807/40000)⟩⟩, ⟨.polynomial 111, [29, 89, 62], ⟨134, true, (564781/1000000)⟩⟩, ⟨.polynomial 139, [59, 89, 3], ⟨349, false, (368979/500000)⟩⟩, ⟨.polynomial 59, [29, 20, 87], ⟨349, true, (102059/200000)⟩⟩, ⟨.polynomial 62, [92, 66, 27], ⟨138, true, (91183/250000)⟩⟩, ⟨.polynomial 63, [93, 92, 43], ⟨139, true, (429207/1000000)⟩⟩, ⟨.polynomial 159, [73, 23, 71], ⟨139, false, (309057/500000)⟩⟩, ⟨.polynomial 112, [44, 92, 66], ⟨145, true, (324639/1000000)⟩⟩]
def state94 : List Endpoint := [⟨145, true, (324639/1000000)⟩, ⟨139, false, (309057/500000)⟩, ⟨139, true, (429207/1000000)⟩, ⟨138, true, (91183/250000)⟩, ⟨349, true, (102059/200000)⟩, ⟨349, false, (368979/500000)⟩, ⟨134, true, (564781/1000000)⟩, ⟨289, true, (26807/40000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 160, [63, 9, 28], ⟨489, false, (19987/31250)⟩⟩, ⟨.polynomial 64, [42, 93, 89], ⟨489, true, (400591/1000000)⟩⟩, ⟨.polynomial 149, [68, 30, 90], ⟨678, true, (209097/1000000)⟩⟩, ⟨.polynomial 161, [26, 67], ⟨345, true, (79987/500000)⟩⟩, ⟨.polynomial 140, [2, 13], ⟨468, true, (37717/200000)⟩⟩, ⟨.polynomial 141, [34], ⟨123, true, (88223/500000)⟩⟩, ⟨.polynomial 66, [6], ⟨134, false, (675361/1000000)⟩⟩, ⟨.polynomial 66, [13], ⟨145, false, (435219/1000000)⟩⟩]
def state95 : List Endpoint := [⟨145, false, (435219/1000000)⟩, ⟨134, false, (675361/1000000)⟩, ⟨123, true, (88223/500000)⟩, ⟨468, true, (37717/200000)⟩, ⟨345, true, (79987/500000)⟩, ⟨678, true, (209097/1000000)⟩, ⟨489, true, (400591/1000000)⟩, ⟨489, false, (19987/31250)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 67, [4], ⟨135, false, (420013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [96, 111, 49, 60, 26, 112, 107], ⟨368, true, (62667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [95, 58, 114, 61, 63, 21, 36], ⟨146, true, (31181/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 59, 115, 62, 55, 68, 52], ⟨467, true, (115233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [97, 60, 116, 63, 27, 22, 10], ⟨469, true, (118139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [98, 61, 117, 64, 56, 40, 101], ⟨679, true, (129077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 69, 28, 51, 119, 16, 105], ⟨169, true, (244679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [99, 57, 121, 33, 67, 112], ⟨157, true, (3079/31250)⟩⟩]
def state96 : List Endpoint := [⟨157, true, (3079/31250)⟩, ⟨169, true, (244679/1000000)⟩, ⟨679, true, (129077/1000000)⟩, ⟨469, true, (118139/250000)⟩, ⟨467, true, (115233/500000)⟩, ⟨146, true, (31181/100000)⟩, ⟨368, true, (62667/500000)⟩, ⟨135, false, (420013/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [100, 58, 122, 34, 121, 18, 107], ⟨179, true, (129101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [100, 7, 121, 54, 78, 76, 49], ⟨167, true, (208917/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [80, 108, 57, 124, 99, 122], ⟨78, false, (552527/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,1, false⟩, [81, 109, 58, 125, 72, 11, 8], ⟨147, false, (39901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,7, false⟩, [74, 43, 121, 122, 98, 0, 4], ⟨167, false, (147769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [100, 8, 68, 123, 129, 74, 126], ⟨16, true, (14909/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [101, 9, 69, 124, 101], ⟨269, false, (36119/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [102, 10, 70, 125, 35, 117], ⟨456, true, (245787/1000000)⟩⟩]
def state97 : List Endpoint := [⟨456, true, (245787/1000000)⟩, ⟨269, false, (36119/125000)⟩, ⟨16, true, (14909/125000)⟩, ⟨167, false, (147769/500000)⟩, ⟨147, false, (39901/200000)⟩, ⟨78, false, (552527/1000000)⟩, ⟨167, true, (208917/1000000)⟩, ⟨179, true, (129101/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 7,9, true⟩, [103, 11, 71, 126, 80, 116], ⟨679, false, (199129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [104, 12, 72, 127, 101, 23], ⟨689, false, (219111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [105, 118, 53, 83, 55, 30], ⟨347, true, (16481/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [106, 119, 54, 84, 40, 32], ⟨379, false, (129719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [21, 17, 124, 64, 21], ⟨346, false, (270551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [22, 18, 125, 65, 25, 20], ⟨356, false, (39311/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [23, 19, 126, 66, 102, 22], ⟨456, false, (78907/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [22, 15, 90, 73, 103, 24], ⟨347, false, (411989/1000000)⟩⟩]
def state98 : List Endpoint := [⟨347, false, (411989/1000000)⟩, ⟨456, false, (78907/250000)⟩, ⟨356, false, (39311/125000)⟩, ⟨346, false, (270551/1000000)⟩, ⟨379, false, (129719/500000)⟩, ⟨347, true, (16481/62500)⟩, ⟨689, false, (219111/500000)⟩, ⟨679, false, (199129/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨347, false, (411989/1000000)⟩, ⟨456, false, (78907/250000)⟩, ⟨356, false, (39311/125000)⟩, ⟨346, false, (270551/1000000)⟩, ⟨379, false, (129719/500000)⟩, ⟨347, true, (16481/62500)⟩, ⟨689, false, (219111/500000)⟩, ⟨679, false, (199129/1000000)⟩, ⟨456, true, (245787/1000000)⟩, ⟨269, false, (36119/125000)⟩, ⟨16, true, (14909/125000)⟩, ⟨167, false, (147769/500000)⟩, ⟨78, false, (552527/1000000)⟩, ⟨167, true, (208917/1000000)⟩, ⟨179, true, (129101/1000000)⟩, ⟨157, true, (3079/31250)⟩, ⟨169, true, (244679/1000000)⟩, ⟨679, true, (129077/1000000)⟩, ⟨469, true, (118139/250000)⟩, ⟨467, true, (115233/500000)⟩, ⟨146, true, (31181/100000)⟩, ⟨368, true, (62667/500000)⟩, ⟨134, false, (675361/1000000)⟩, ⟨123, true, (88223/500000)⟩, ⟨468, true, (37717/200000)⟩, ⟨678, true, (209097/1000000)⟩, ⟨489, true, (400591/1000000)⟩, ⟨489, false, (19987/31250)⟩, ⟨139, false, (309057/500000)⟩, ⟨139, true, (429207/1000000)⟩, ⟨138, true, (91183/250000)⟩, ⟨349, false, (368979/500000)⟩, ⟨289, true, (26807/40000)⟩, ⟨128, true, (58971/125000)⟩, ⟨469, false, (108281/200000)⟩, ⟨239, true, (410111/1000000)⟩, ⟨56, true, (24421/62500)⟩, ⟨49, true, (214081/500000)⟩, ⟨45, true, (101467/250000)⟩, ⟨37, false, (607489/1000000)⟩, ⟨34, true, (63041/125000)⟩, ⟨28, true, (193081/500000)⟩, ⟨24, true, (473311/1000000)⟩, ⟨379, true, (77841/500000)⟩, ⟨689, true, (321849/1000000)⟩, ⟨234, true, (88223/500000)⟩, ⟨568, true, (139243/500000)⟩, ⟨168, true, (36741/250000)⟩, ⟨178, true, (67719/250000)⟩, ⟨578, true, (171611/1000000)⟩, ⟨29, true, (54953/250000)⟩, ⟨346, true, (175879/1000000)⟩, ⟨36, true, (113077/1000000)⟩, ⟨69, true, (143413/500000)⟩, ⟨67, true, (3199/15625)⟩, ⟨46, true, (53843/250000)⟩, ⟨478, true, (214591/1000000)⟩, ⟨357, true, (41401/250000)⟩, ⟨47, true, (179339/1000000)⟩, ⟨269, true, (220103/1000000)⟩, ⟨268, true, (128223/1000000)⟩, ⟨126, true, (196581/1000000)⟩, ⟨236, true, (6063/62500)⟩, ⟨15, true, (125559/1000000)⟩, ⟨14, true, (194999/1000000)⟩, ⟨367, true, (21719/200000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨129, false, (106062542053/250000000000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨57, false, (43386759241/250000000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 39, 40, 41, 45, 46, 47, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 84, 85, 92, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [68, 13, 65, 88, 76, 63, 75], ⟨56, false, (542703/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [69, 14, 66, 89, 23, 86], ⟨146, false, (80653/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [36, 19, 86, 21, 66, 12, 99], ⟨17, true, (12183/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [30, 83, 87, 59, 45, 44, 53], ⟨27, true, (14043/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [31, 84, 88, 60, 55, 25, 91], ⟨367, true, (13719/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 85, 86, 54, 94, 35, 34], ⟨137, true, (428373/1000000)⟩⟩, ⟨.polynomial 0, [2, 104, 98], ⟨25, true, (23343/50000)⟩⟩, ⟨.polynomial 162, [59, 61, 2], ⟨37, true, (85513/200000)⟩⟩]
def state99 : List Endpoint := [⟨37, true, (85513/200000)⟩, ⟨25, true, (23343/50000)⟩, ⟨137, true, (428373/1000000)⟩, ⟨367, true, (13719/125000)⟩, ⟨27, true, (14043/50000)⟩, ⟨17, true, (12183/100000)⟩, ⟨146, false, (80653/200000)⟩, ⟨56, false, (542703/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 72, [70, 99, 3], ⟨237, true, (3747/12500)⟩⟩, ⟨.polynomial 2, [103, 102, 17], ⟨245, true, (431787/1000000)⟩⟩, ⟨.polynomial 114, [104, 71, 30], ⟨124, true, (601391/1000000)⟩⟩, ⟨.polynomial 74, [105, 102, 30], ⟨247, true, (208233/500000)⟩⟩, ⟨.polynomial 129, [106, 71, 30], ⟨249, true, (785659/1000000)⟩⟩, ⟨.polynomial 150, [85, 1, 97], ⟨279, false, (172521/500000)⟩⟩, ⟨.polynomial 75, [105, 74, 39], ⟨278, true, (5379/12500)⟩⟩, ⟨.polynomial 77, [66, 103, 35], ⟨134, true, (580689/1000000)⟩⟩]
def state100 : List Endpoint := [⟨134, true, (580689/1000000)⟩, ⟨278, true, (5379/12500)⟩, ⟨279, false, (172521/500000)⟩, ⟨249, true, (785659/1000000)⟩, ⟨247, true, (208233/500000)⟩, ⟨124, true, (601391/1000000)⟩, ⟨245, true, (431787/1000000)⟩, ⟨237, true, (3747/12500)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 4, [21, 59, 100], ⟨349, true, (256189/500000)⟩⟩, ⟨.polynomial 79, [105, 38, 64], ⟨138, true, (182649/500000)⟩⟩, ⟨.polynomial 80, [106, 105, 34], ⟨139, true, (430679/1000000)⟩⟩, ⟨.polynomial 82, [104, 103, 33], ⟨149, true, (315101/1000000)⟩⟩, ⟨.polynomial 83, [35, 102, 33], ⟨156, true, (80089/200000)⟩⟩, ⟨.polynomial 84, [103, 102, 38], ⟨569, true, (315077/1000000)⟩⟩, ⟨.polynomial 88, [112, 3, 5, 4, 44], ⟨389, true, (336447/1000000)⟩⟩, ⟨.polynomial 89, [112, 18, 80, 111, 91], ⟨356, true, (17207/100000)⟩⟩]
def state101 : List Endpoint := [⟨356, true, (17207/100000)⟩, ⟨389, true, (336447/1000000)⟩, ⟨569, true, (315077/1000000)⟩, ⟨156, true, (80089/200000)⟩, ⟨149, true, (315101/1000000)⟩, ⟨139, true, (430679/1000000)⟩, ⟨138, true, (182649/500000)⟩, ⟨349, true, (256189/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 151, [64, 50, 61, 114, 55], ⟨48, true, (163863/500000)⟩⟩, ⟨.polynomial 15, [70, 51, 12, 115, 56], ⟨248, true, (24349/125000)⟩⟩, ⟨.polynomial 115, [98, 27, 120, 112, 44], ⟨245, false, (276219/500000)⟩⟩, ⟨.polynomial 16, [11, 53, 117, 7, 58], ⟨148, true, (354929/1000000)⟩⟩, ⟨.polynomial 116, [128, 22, 25, 51, 99], ⟨13, true, (149681/1000000)⟩⟩, ⟨.polynomial 19, [129, 9, 126, 18, 99], ⟨14, true, (25113/125000)⟩⟩, ⟨.polynomial 117, [130, 78, 27, 63, 101], ⟨18, true, (201739/1000000)⟩⟩, ⟨.polynomial 20, [2, 114, 128, 120, 59], ⟨15, true, (63469/500000)⟩⟩]
def state102 : List Endpoint := [⟨15, true, (63469/500000)⟩, ⟨18, true, (201739/1000000)⟩, ⟨14, true, (25113/125000)⟩, ⟨13, true, (149681/1000000)⟩, ⟨148, true, (354929/1000000)⟩, ⟨245, false, (276219/500000)⟩, ⟨248, true, (24349/125000)⟩, ⟨48, true, (163863/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨15, true, (63469/500000)⟩, ⟨18, true, (201739/1000000)⟩, ⟨14, true, (25113/125000)⟩, ⟨13, true, (149681/1000000)⟩, ⟨148, true, (354929/1000000)⟩, ⟨245, false, (276219/500000)⟩, ⟨248, true, (24349/125000)⟩, ⟨48, true, (163863/500000)⟩, ⟨356, true, (17207/100000)⟩, ⟨389, true, (336447/1000000)⟩, ⟨569, true, (315077/1000000)⟩, ⟨156, true, (80089/200000)⟩, ⟨149, true, (315101/1000000)⟩, ⟨139, true, (430679/1000000)⟩, ⟨138, true, (182649/500000)⟩, ⟨134, true, (580689/1000000)⟩, ⟨278, true, (5379/12500)⟩, ⟨279, false, (172521/500000)⟩, ⟨249, true, (785659/1000000)⟩, ⟨247, true, (208233/500000)⟩, ⟨245, true, (431787/1000000)⟩, ⟨237, true, (3747/12500)⟩, ⟨37, true, (85513/200000)⟩, ⟨25, true, (23343/50000)⟩, ⟨137, true, (428373/1000000)⟩, ⟨367, true, (13719/125000)⟩, ⟨27, true, (14043/50000)⟩, ⟨17, true, (12183/100000)⟩, ⟨146, false, (80653/200000)⟩, ⟨56, false, (542703/1000000)⟩, ⟨347, false, (411989/1000000)⟩, ⟨456, false, (78907/250000)⟩, ⟨356, false, (39311/125000)⟩, ⟨346, false, (270551/1000000)⟩, ⟨379, false, (129719/500000)⟩, ⟨689, false, (219111/500000)⟩, ⟨679, false, (199129/1000000)⟩, ⟨269, false, (36119/125000)⟩, ⟨16, true, (14909/125000)⟩, ⟨167, false, (147769/500000)⟩, ⟨78, false, (552527/1000000)⟩, ⟨679, true, (129077/1000000)⟩, ⟨469, true, (118139/250000)⟩, ⟨467, true, (115233/500000)⟩, ⟨146, true, (31181/100000)⟩, ⟨368, true, (62667/500000)⟩, ⟨134, false, (675361/1000000)⟩, ⟨123, true, (88223/500000)⟩, ⟨468, true, (37717/200000)⟩, ⟨489, true, (400591/1000000)⟩, ⟨349, false, (368979/500000)⟩, ⟨289, true, (26807/40000)⟩, ⟨469, false, (108281/200000)⟩, ⟨239, true, (410111/1000000)⟩, ⟨56, true, (24421/62500)⟩, ⟨49, true, (214081/500000)⟩, ⟨45, true, (101467/250000)⟩, ⟨37, false, (607489/1000000)⟩, ⟨379, true, (77841/500000)⟩, ⟨689, true, (321849/1000000)⟩, ⟨568, true, (139243/500000)⟩, ⟨168, true, (36741/250000)⟩, ⟨346, true, (175879/1000000)⟩, ⟨69, true, (143413/500000)⟩, ⟨46, true, (53843/250000)⟩, ⟨47, true, (179339/1000000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨58, false, (864287808993/1000000000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 58, 63, 64, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 83, 85, 87, 90, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 163, [86, 83, 24, 44, 46], ⟨167, true, (210583/1000000)⟩⟩, ⟨.polynomial 130, [65, 90, 55, 91, 32], ⟨26, true, (17859/100000)⟩⟩, ⟨.polynomial 143, [92, 10, 91, 64, 33], ⟨236, true, (102523/1000000)⟩⟩, ⟨.polynomial 92, [93, 14, 92, 47, 34], ⟨126, true, (104933/500000)⟩⟩, ⟨.polynomial 164, [94, 84, 93, 47, 35], ⟨267, true, (95309/1000000)⟩⟩, ⟨.polynomial 144, [95, 65, 94, 53, 36], ⟨268, true, (68811/500000)⟩⟩, ⟨.polynomial 93, [96, 16, 95, 48, 37], ⟨269, true, (58019/250000)⟩⟩, ⟨.polynomial 165, [93, 50, 32, 51, 46], ⟨346, true, (188317/1000000)⟩⟩]
def state103 : List Endpoint := [⟨346, true, (188317/1000000)⟩, ⟨269, true, (58019/250000)⟩, ⟨268, true, (68811/500000)⟩, ⟨267, true, (95309/1000000)⟩, ⟨126, true, (104933/500000)⟩, ⟨236, true, (102523/1000000)⟩, ⟨26, true, (17859/100000)⟩, ⟨167, true, (210583/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 145, [94, 50, 93, 52, 41], ⟨169, true, (13481/50000)⟩⟩, ⟨.polynomial 166, [31, 97, 103, 30, 85], ⟨357, true, (166609/1000000)⟩⟩, ⟨.polynomial 94, [75, 98, 104, 29, 86], ⟨457, true, (68241/500000)⟩⟩, ⟨.polynomial 95, [37, 94, 38, 30, 81], ⟨47, true, (187563/1000000)⟩⟩, ⟨.polynomial 167, [106, 36, 39, 2, 69], ⟨157, true, (6187/62500)⟩⟩, ⟨.polynomial 21, [32, 91, 29, 95, 30], ⟨478, true, (57059/250000)⟩⟩, ⟨.polynomial 168, [38, 96, 72, 97, 44], ⟨179, true, (131841/1000000)⟩⟩, ⟨.polynomial 169, [39, 95, 40, 2, 54], ⟨357, true, (85781/500000)⟩⟩]
def state104 : List Endpoint := [⟨357, true, (85781/500000)⟩, ⟨179, true, (131841/1000000)⟩, ⟨478, true, (57059/250000)⟩, ⟨157, true, (6187/62500)⟩, ⟨47, true, (187563/1000000)⟩, ⟨457, true, (68241/500000)⟩, ⟨357, true, (166609/1000000)⟩, ⟨169, true, (13481/50000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 133, [63, 110, 40, 39, 37, 16, 90], ⟨127, true, (293791/1000000)⟩⟩, ⟨.polynomial 134, [63, 90, 31, 73, 104, 17, 112], ⟨148, false, (61043/100000)⟩⟩, ⟨.polynomial 28, [24, 81, 67, 16, 36, 110, 87], ⟨46, true, (234613/1000000)⟩⟩, ⟨.polynomial 135, [0, 43, 62, 22, 7, 105, 65], ⟨67, true, (112859/500000)⟩⟩, ⟨.polynomial 153, [27, 33, 69, 23, 75, 34, 66], ⟨89, true, (132341/250000)⟩⟩, ⟨.polynomial 126, [117, 46, 48, 18, 47, 107, 91], ⟨36, true, (119133/1000000)⟩⟩, ⟨.polynomial 170, [91, 55, 113, 64, 31, 112, 75], ⟨468, false, (76053/200000)⟩⟩, ⟨.polynomial 154, [114, 105, 32, 42, 76, 9, 92], ⟨347, true, (70909/250000)⟩⟩]
def state105 : List Endpoint := [⟨347, true, (70909/250000)⟩, ⟨468, false, (76053/200000)⟩, ⟨36, true, (119133/1000000)⟩, ⟨89, true, (132341/250000)⟩, ⟨67, true, (112859/500000)⟩, ⟨46, true, (234613/1000000)⟩, ⟨148, false, (61043/100000)⟩, ⟨127, true, (293791/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 136, [72, 103, 83, 13, 73, 104, 76], ⟨578, true, (9117/50000)⟩⟩, ⟨.polynomial 171, [1, 86, 11, 111, 112, 24, 53], ⟨378, true, (102283/500000)⟩⟩, ⟨.polynomial 127, [30, 51, 40, 69, 113, 25, 72], ⟨678, true, (105667/500000)⟩⟩, ⟨.polynomial 137, [123, 0, 10, 119, 54, 21, 103], ⟨168, true, (9813/62500)⟩⟩, ⟨.polynomial 138, [115, 21, 34, 113, 119, 70, 63], ⟨234, true, (47719/250000)⟩⟩, ⟨.polynomial 105, [33, 114, 43, 71, 116, 20, 75], ⟨689, true, (68321/200000)⟩⟩, ⟨.polynomial 172, [45, 108, 42, 4, 43, 16, 80], ⟨178, true, (9179/31250)⟩⟩, ⟨.polynomial 173, [33, 72, 69, 113, 12, 16, 59], ⟨79, true, (84257/500000)⟩⟩]
def state106 : List Endpoint := [⟨79, true, (84257/500000)⟩, ⟨178, true, (9179/31250)⟩, ⟨689, true, (68321/200000)⟩, ⟨234, true, (47719/250000)⟩, ⟨168, true, (9813/62500)⟩, ⟨678, true, (105667/500000)⟩, ⟨378, true, (102283/500000)⟩, ⟨578, true, (9117/50000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨79, true, (84257/500000)⟩, ⟨178, true, (9179/31250)⟩, ⟨689, true, (68321/200000)⟩, ⟨234, true, (47719/250000)⟩, ⟨168, true, (9813/62500)⟩, ⟨578, true, (9117/50000)⟩, ⟨468, false, (76053/200000)⟩, ⟨36, true, (119133/1000000)⟩, ⟨89, true, (132341/250000)⟩, ⟨67, true, (112859/500000)⟩, ⟨46, true, (234613/1000000)⟩, ⟨148, false, (61043/100000)⟩, ⟨357, true, (85781/500000)⟩, ⟨179, true, (131841/1000000)⟩, ⟨478, true, (57059/250000)⟩, ⟨157, true, (6187/62500)⟩, ⟨47, true, (187563/1000000)⟩, ⟨457, true, (68241/500000)⟩, ⟨169, true, (13481/50000)⟩, ⟨346, true, (188317/1000000)⟩, ⟨269, true, (58019/250000)⟩, ⟨268, true, (68811/500000)⟩, ⟨267, true, (95309/1000000)⟩, ⟨126, true, (104933/500000)⟩, ⟨26, true, (17859/100000)⟩, ⟨15, true, (63469/500000)⟩, ⟨18, true, (201739/1000000)⟩, ⟨14, true, (25113/125000)⟩, ⟨245, false, (276219/500000)⟩, ⟨138, true, (182649/500000)⟩, ⟨134, true, (580689/1000000)⟩, ⟨245, true, (431787/1000000)⟩, ⟨25, true, (23343/50000)⟩, ⟨137, true, (428373/1000000)⟩, ⟨367, true, (13719/125000)⟩, ⟨56, false, (542703/1000000)⟩, ⟨456, false, (78907/250000)⟩, ⟨356, false, (39311/125000)⟩, ⟨379, false, (129719/500000)⟩, ⟨679, false, (199129/1000000)⟩, ⟨269, false, (36119/125000)⟩, ⟨167, false, (147769/500000)⟩, ⟨78, false, (552527/1000000)⟩, ⟨679, true, (129077/1000000)⟩, ⟨469, true, (118139/250000)⟩, ⟨467, true, (115233/500000)⟩, ⟨146, true, (31181/100000)⟩, ⟨368, true, (62667/500000)⟩, ⟨134, false, (675361/1000000)⟩, ⟨489, true, (400591/1000000)⟩, ⟨289, true, (26807/40000)⟩, ⟨179, false, (7551147449/31250000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨137, false, (133039778571/250000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨79, false, (42557177681/125000000000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 37, 46, 47, 52, 55, 56, 57, 61, 63, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 81, 83, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 155, [31, 43, 73, 66, 74, 63, 36], ⟨279, true, (46277/200000)⟩⟩, ⟨.polynomial 46, [31, 63, 30, 67, 72, 14, 39], ⟨148, true, (77273/200000)⟩⟩, ⟨.polynomial 46, [32, 64, 31, 68, 73, 15, 13], ⟨379, true, (10263/62500)⟩⟩, ⟨.polynomial 156, [35, 65, 75, 11, 81, 53, 63], ⟨589, true, (15269/40000)⟩⟩, ⟨.polynomial 157, [35, 6, 77, 53, 78, 0, 58], ⟨456, true, (257757/1000000)⟩⟩, ⟨.polynomial 157, [36, 7, 78, 54, 79, 1, 41], ⟨289, true, (348917/500000)⟩⟩, ⟨.polynomial 50, [13, 15, 40], ⟨37, true, (454603/1000000)⟩⟩, ⟨.polynomial 106, [14, 83, 54], ⟨38, true, (337467/1000000)⟩⟩]
def state107 : List Endpoint := [⟨38, true, (337467/1000000)⟩, ⟨37, true, (454603/1000000)⟩, ⟨289, true, (348917/500000)⟩, ⟨456, true, (257757/1000000)⟩, ⟨589, true, (15269/40000)⟩, ⟨379, true, (10263/62500)⟩, ⟨148, true, (77273/200000)⟩, ⟨279, true, (46277/200000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 174, [18, 43, 44], ⟨45, false, (311859/500000)⟩⟩, ⟨.polynomial 52, [25, 87, 26], ⟨45, true, (83409/200000)⟩⟩, ⟨.polynomial 53, [26, 10, 76], ⟨49, true, (449077/1000000)⟩⟩, ⟨.polynomial 54, [89, 20, 75], ⟨56, true, (205859/500000)⟩⟩, ⟨.polynomial 175, [54, 69, 74], ⟨89, false, (159997/200000)⟩⟩, ⟨.polynomial 56, [87, 86, 8], ⟨245, true, (443757/1000000)⟩⟩, ⟨.polynomial 120, [88, 37, 60], ⟨124, true, (153669/250000)⟩⟩, ⟨.polynomial 57, [89, 37, 60], ⟨247, true, (16751/40000)⟩⟩]
def state108 : List Endpoint := [⟨247, true, (16751/40000)⟩, ⟨124, true, (153669/250000)⟩, ⟨245, true, (443757/1000000)⟩, ⟨89, false, (159997/200000)⟩, ⟨56, true, (205859/500000)⟩, ⟨49, true, (449077/1000000)⟩, ⟨45, true, (83409/200000)⟩, ⟨45, false, (311859/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 121, [90, 36, 60], ⟨249, true, (12463/15625)⟩⟩, ⟨.polynomial 121, [91, 73, 37], ⟨469, false, (66179/125000)⟩⟩, ⟨.polynomial 176, [74, 12, 67], ⟨248, true, (243917/1000000)⟩⟩, ⟨.polynomial 109, [42, 40, 23], ⟨128, true, (31531/62500)⟩⟩, ⟨.polynomial 110, [41, 40, 22], ⟨289, true, (711303/1000000)⟩⟩, ⟨.polynomial 111, [40, 91, 67], ⟨134, true, (593127/1000000)⟩⟩, ⟨.polynomial 111, [70, 41, 92], ⟨146, false, (98511/250000)⟩⟩, ⟨.polynomial 177, [35, 56, 38], ⟨135, true, (698927/1000000)⟩⟩]
def state109 : List Endpoint := [⟨135, true, (698927/1000000)⟩, ⟨146, false, (98511/250000)⟩, ⟨134, true, (593127/1000000)⟩, ⟨289, true, (711303/1000000)⟩, ⟨128, true, (31531/62500)⟩, ⟨248, true, (243917/1000000)⟩, ⟨469, false, (66179/125000)⟩, ⟨249, true, (12463/15625)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 62, [94, 71, 28], ⟨138, true, (187671/500000)⟩⟩, ⟨.polynomial 63, [95, 94, 43], ⟨139, true, (22781/50000)⟩⟩, ⟨.polynomial 159, [79, 23, 77], ⟨139, false, (152397/250000)⟩⟩, ⟨.polynomial 112, [44, 94, 42], ⟨145, true, (164237/500000)⟩⟩, ⟨.polynomial 178, [5, 72, 46], ⟨149, true, (87033/250000)⟩⟩, ⟨.polynomial 160, [11, 78, 31], ⟨468, true, (53191/250000)⟩⟩, ⟨.polynomial 160, [36, 12, 32], ⟨489, false, (142023/250000)⟩⟩, ⟨.polynomial 64, [45, 97, 93], ⟨489, true, (103559/250000)⟩⟩]
def state110 : List Endpoint := [⟨489, true, (103559/250000)⟩, ⟨489, false, (142023/250000)⟩, ⟨468, true, (53191/250000)⟩, ⟨149, true, (87033/250000)⟩, ⟨145, true, (164237/500000)⟩, ⟨139, false, (152397/250000)⟩, ⟨139, true, (22781/50000)⟩, ⟨138, true, (187671/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 149, [71, 34, 94], ⟨678, true, (58869/250000)⟩⟩, ⟨.polynomial 179, [51, 73], ⟨129, true, (24183/125000)⟩⟩, ⟨.polynomial 161, [29, 71], ⟨345, true, (89259/500000)⟩⟩, ⟨.polynomial 180, [76, 86], ⟨169, false, (193467/500000)⟩⟩, ⟨.polynomial 141, [39], ⟨123, true, (47719/250000)⟩⟩, ⟨.polynomial 66, [9], ⟨134, false, (335763/500000)⟩⟩, ⟨.polynomial 66, [16], ⟨145, false, (406873/1000000)⟩⟩, ⟨.polynomial 67, [4], ⟨135, false, (410741/500000)⟩⟩]
def state111 : List Endpoint := [⟨135, false, (410741/500000)⟩, ⟨145, false, (406873/1000000)⟩, ⟨134, false, (335763/500000)⟩, ⟨123, true, (47719/250000)⟩, ⟨169, false, (193467/500000)⟩, ⟨345, true, (89259/500000)⟩, ⟨129, true, (24183/125000)⟩, ⟨678, true, (58869/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨135, false, (410741/500000)⟩, ⟨145, false, (406873/1000000)⟩, ⟨134, false, (335763/500000)⟩, ⟨123, true, (47719/250000)⟩, ⟨169, false, (193467/500000)⟩, ⟨129, true, (24183/125000)⟩, ⟨678, true, (58869/250000)⟩, ⟨489, true, (103559/250000)⟩, ⟨489, false, (142023/250000)⟩, ⟨468, true, (53191/250000)⟩, ⟨149, true, (87033/250000)⟩, ⟨139, false, (152397/250000)⟩, ⟨139, true, (22781/50000)⟩, ⟨138, true, (187671/500000)⟩, ⟨135, true, (698927/1000000)⟩, ⟨289, true, (711303/1000000)⟩, ⟨128, true, (31531/62500)⟩, ⟨248, true, (243917/1000000)⟩, ⟨469, false, (66179/125000)⟩, ⟨249, true, (12463/15625)⟩, ⟨247, true, (16751/40000)⟩, ⟨124, true, (153669/250000)⟩, ⟨245, true, (443757/1000000)⟩, ⟨89, false, (159997/200000)⟩, ⟨56, true, (205859/500000)⟩, ⟨49, true, (449077/1000000)⟩, ⟨45, true, (83409/200000)⟩, ⟨45, false, (311859/500000)⟩, ⟨38, true, (337467/1000000)⟩, ⟨37, true, (454603/1000000)⟩, ⟨456, true, (257757/1000000)⟩, ⟨148, true, (77273/200000)⟩, ⟨279, true, (46277/200000)⟩, ⟨79, true, (84257/500000)⟩, ⟨178, true, (9179/31250)⟩, ⟨689, true, (68321/200000)⟩, ⟨168, true, (9813/62500)⟩, ⟨578, true, (9117/50000)⟩, ⟨36, true, (119133/1000000)⟩, ⟨67, true, (112859/500000)⟩, ⟨46, true, (234613/1000000)⟩, ⟨357, true, (85781/500000)⟩, ⟨478, true, (57059/250000)⟩, ⟨47, true, (187563/1000000)⟩, ⟨346, true, (188317/1000000)⟩, ⟨269, true, (58019/250000)⟩, ⟨268, true, (68811/500000)⟩, ⟨267, true, (95309/1000000)⟩, ⟨126, true, (104933/500000)⟩, ⟨26, true, (17859/100000)⟩, ⟨15, true, (63469/500000)⟩, ⟨18, true, (201739/1000000)⟩, ⟨14, true, (25113/125000)⟩, ⟨245, false, (276219/500000)⟩, ⟨137, true, (428373/1000000)⟩, ⟨56, false, (542703/1000000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨35, false, (866093/1000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨24, false, (68408243757/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 40, 41, 42, 44, 45, 47, 49, 50, 52, 54, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 73, 75, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 67, [14], ⟨345, false, (301073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 77, 41, 50, 29, 78, 74], ⟨368, true, (63117/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 48, 80, 51, 54, 23, 33], ⟨146, true, (167719/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 49, 81, 52, 46, 23, 45], ⟨467, true, (60403/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [65, 50, 82, 53, 29, 23, 11], ⟨469, true, (490239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [66, 51, 83, 54, 38, 37, 69], ⟨679, true, (136707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [66, 47, 86, 35, 56, 20], ⟨157, true, (50097/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [62, 73, 46, 87, 34, 47], ⟨47, false, (92437/250000)⟩⟩]
def state112 : List Endpoint := [⟨47, false, (92437/250000)⟩, ⟨157, true, (50097/500000)⟩, ⟨679, true, (136707/1000000)⟩, ⟨469, true, (490239/1000000)⟩, ⟨467, true, (60403/250000)⟩, ⟨146, true, (167719/500000)⟩, ⟨368, true, (63117/500000)⟩, ⟨345, false, (301073/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,1, false⟩, [63, 74, 47, 88, 60, 9, 5], ⟨147, false, (43879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, false⟩, [62, 39, 84, 85, 71, 1, 89], ⟨67, false, (78971/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,7, false⟩, [63, 40, 85, 86, 68, 1, 3], ⟨167, false, (142243/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [70, 6, 56, 87, 28, 26], ⟨268, true, (143659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [71, 7, 57, 88, 71], ⟨269, false, (271269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [72, 8, 58, 89, 35, 83], ⟨456, true, (264709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [73, 9, 59, 90, 71, 21], ⟨689, false, (41693/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 83, 47, 35, 32, 22], ⟨478, true, (114777/500000)⟩⟩]
def state113 : List Endpoint := [⟨478, true, (114777/500000)⟩, ⟨689, false, (41693/100000)⟩, ⟨456, true, (264709/1000000)⟩, ⟨269, false, (271269/1000000)⟩, ⟨268, true, (143659/1000000)⟩, ⟨167, false, (142243/500000)⟩, ⟨67, false, (78971/250000)⟩, ⟨147, false, (43879/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [73, 51, 61, 4, 97, 67, 95], ⟨16, true, (30633/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 14, 89, 61, 19], ⟨346, false, (15193/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [20, 15, 90, 62, 17, 19], ⟨456, false, (297677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [21, 16, 91, 63, 21], ⟨146, false, (390209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [22, 17, 92, 64, 32, 30], ⟨169, true, (137901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,6, false⟩, [21, 14, 75, 62, 65, 2, 1], ⟨467, false, (67849/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [30, 86, 90, 6, 74, 73, 101], ⟨17, true, (25693/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [31, 87, 91, 7, 44, 39, 28], ⟨127, true, (39167/125000)⟩⟩]
def state114 : List Endpoint := [⟨127, true, (39167/125000)⟩, ⟨17, true, (25693/200000)⟩, ⟨467, false, (67849/250000)⟩, ⟨169, true, (137901/500000)⟩, ⟨146, false, (390209/1000000)⟩, ⟨456, false, (297677/1000000)⟩, ⟨346, false, (15193/62500)⟩, ⟨16, true, (30633/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨127, true, (39167/125000)⟩, ⟨17, true, (25693/200000)⟩, ⟨467, false, (67849/250000)⟩, ⟨169, true, (137901/500000)⟩, ⟨146, false, (390209/1000000)⟩, ⟨456, false, (297677/1000000)⟩, ⟨346, false, (15193/62500)⟩, ⟨16, true, (30633/250000)⟩, ⟨478, true, (114777/500000)⟩, ⟨689, false, (41693/100000)⟩, ⟨456, true, (264709/1000000)⟩, ⟨269, false, (271269/1000000)⟩, ⟨268, true, (143659/1000000)⟩, ⟨167, false, (142243/500000)⟩, ⟨67, false, (78971/250000)⟩, ⟨157, true, (50097/500000)⟩, ⟨679, true, (136707/1000000)⟩, ⟨469, true, (490239/1000000)⟩, ⟨467, true, (60403/250000)⟩, ⟨146, true, (167719/500000)⟩, ⟨368, true, (63117/500000)⟩, ⟨134, false, (335763/500000)⟩, ⟨123, true, (47719/250000)⟩, ⟨169, false, (193467/500000)⟩, ⟨678, true, (58869/250000)⟩, ⟨489, false, (142023/250000)⟩, ⟨468, true, (53191/250000)⟩, ⟨149, true, (87033/250000)⟩, ⟨139, false, (152397/250000)⟩, ⟨139, true, (22781/50000)⟩, ⟨138, true, (187671/500000)⟩, ⟨135, true, (698927/1000000)⟩, ⟨248, true, (243917/1000000)⟩, ⟨469, false, (66179/125000)⟩, ⟨89, false, (159997/200000)⟩, ⟨56, true, (205859/500000)⟩, ⟨45, true, (83409/200000)⟩, ⟨178, true, (9179/31250)⟩, ⟨168, true, (9813/62500)⟩, ⟨578, true, (9117/50000)⟩, ⟨36, true, (119133/1000000)⟩, ⟨46, true, (234613/1000000)⟩, ⟨357, true, (85781/500000)⟩, ⟨47, true, (187563/1000000)⟩, ⟨346, true, (188317/1000000)⟩, ⟨269, true, (58019/250000)⟩, ⟨267, true, (95309/1000000)⟩, ⟨126, true, (104933/500000)⟩, ⟨589, false, (16375519861/25000000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨249, false, (213627/250000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 41, 42, 47, 48, 50, 58, 60, 61, 62, 64, 65, 67, 68, 69, 71, 72, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 102, 103, 104, 105] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [25, 54, 58, 8, 44, 20, 60], ⟨367, true, (28511/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [26, 55, 59, 9, 20, 39, 4], ⟨167, true, (11711/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 56, 57, 41, 33, 32, 31], ⟨137, true, (443631/1000000)⟩⟩, ⟨.polynomial 2, [67, 66, 13], ⟨245, true, (450709/1000000)⟩⟩, ⟨.polynomial 114, [68, 51, 23], ⟨124, true, (19947/31250)⟩⟩, ⟨.polynomial 74, [69, 51, 23], ⟨247, true, (429921/1000000)⟩⟩, ⟨.polynomial 129, [70, 51, 23], ⟨249, true, (163063/200000)⟩⟩, ⟨.polynomial 150, [58, 1, 65], ⟨279, false, (331587/1000000)⟩⟩]
def state115 : List Endpoint := [⟨279, false, (331587/1000000)⟩, ⟨249, true, (163063/200000)⟩, ⟨247, true, (429921/1000000)⟩, ⟨124, true, (19947/31250)⟩, ⟨245, true, (450709/1000000)⟩, ⟨137, true, (443631/1000000)⟩, ⟨167, true, (11711/50000)⟩, ⟨367, true, (28511/250000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 3, [70, 8, 23], ⟨125, true, (50653/100000)⟩⟩, ⟨.polynomial 181, [56, 21, 47], ⟨128, true, (510533/1000000)⟩⟩, ⟨.polynomial 182, [52, 7, 25], ⟨135, true, (715387/1000000)⟩⟩, ⟨.polynomial 183, [19, 69, 65], ⟨489, true, (207777/500000)⟩⟩, ⟨.polynomial 83, [27, 68, 10], ⟨156, true, (213707/500000)⟩⟩, ⟨.polynomial 84, [69, 68, 29], ⟨569, true, (322707/1000000)⟩⟩, ⟨.polynomial 152, [9, 2, 46, 41, 65], ⟨148, true, (81957/200000)⟩⟩, ⟨.polynomial 116, [83, 12, 16, 37, 65], ⟨13, true, (6421/40000)⟩⟩]
def state116 : List Endpoint := [⟨13, true, (6421/40000)⟩, ⟨148, true, (81957/200000)⟩, ⟨569, true, (322707/1000000)⟩, ⟨156, true, (213707/500000)⟩, ⟨489, true, (207777/500000)⟩, ⟨135, true, (715387/1000000)⟩, ⟨128, true, (510533/1000000)⟩, ⟨125, true, (50653/100000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 117, [84, 53, 17, 6, 66], ⟨18, true, (226717/1000000)⟩⟩, ⟨.polynomial 20, [1, 74, 83, 6, 45], ⟨15, true, (13363/100000)⟩⟩, ⟨.polynomial 163, [79, 77, 15, 37, 39], ⟨167, true, (2931/12500)⟩⟩, ⟨.polynomial 184, [59, 36, 60, 79, 25], ⟨69, true, (165007/500000)⟩⟩, ⟨.polynomial 185, [27, 44, 85, 1, 34], ⟨168, true, (1283/8000)⟩⟩, ⟨.polynomial 92, [85, 8, 84, 40, 26], ⟨126, true, (238329/1000000)⟩⟩, ⟨.polynomial 93, [86, 8, 85, 39, 27], ⟨269, true, (253979/1000000)⟩⟩, ⟨.polynomial 93, [87, 9, 86, 40, 34], ⟨456, true, (17419/62500)⟩⟩]
def state117 : List Endpoint := [⟨456, true, (17419/62500)⟩, ⟨269, true, (253979/1000000)⟩, ⟨126, true, (238329/1000000)⟩, ⟨168, true, (1283/8000)⟩, ⟨69, true, (165007/500000)⟩, ⟨167, true, (2931/12500)⟩, ⟨15, true, (13363/100000)⟩, ⟨18, true, (226717/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨456, true, (17419/62500)⟩, ⟨269, true, (253979/1000000)⟩, ⟨126, true, (238329/1000000)⟩, ⟨168, true, (1283/8000)⟩, ⟨69, true, (165007/500000)⟩, ⟨15, true, (13363/100000)⟩, ⟨18, true, (226717/1000000)⟩, ⟨148, true, (81957/200000)⟩, ⟨569, true, (322707/1000000)⟩, ⟨156, true, (213707/500000)⟩, ⟨489, true, (207777/500000)⟩, ⟨125, true, (50653/100000)⟩, ⟨279, false, (331587/1000000)⟩, ⟨249, true, (163063/200000)⟩, ⟨247, true, (429921/1000000)⟩, ⟨245, true, (450709/1000000)⟩, ⟨367, true, (28511/250000)⟩, ⟨17, true, (25693/200000)⟩, ⟨467, false, (67849/250000)⟩, ⟨146, false, (390209/1000000)⟩, ⟨456, false, (297677/1000000)⟩, ⟨346, false, (15193/62500)⟩, ⟨689, false, (41693/100000)⟩, ⟨269, false, (271269/1000000)⟩, ⟨167, false, (142243/500000)⟩, ⟨679, true, (136707/1000000)⟩, ⟨469, true, (490239/1000000)⟩, ⟨467, true, (60403/250000)⟩, ⟨146, true, (167719/500000)⟩, ⟨169, false, (193467/500000)⟩, ⟨489, false, (142023/250000)⟩, ⟨468, true, (53191/250000)⟩, ⟨149, true, (87033/250000)⟩, ⟨248, true, (243917/1000000)⟩, ⟨469, false, (66179/125000)⟩, ⟨89, false, (159997/200000)⟩, ⟨56, true, (205859/500000)⟩, ⟨45, true, (83409/200000)⟩, ⟨47, true, (187563/1000000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨28, false, (33263948259/62500000000)⟩, ⟨27, false, (202992875523/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 23, 25, 26, 28, 29, 30, 33, 35, 37, 40, 41, 42, 43, 47, 49, 50, 51, 56, 57, 58, 59, 60, 67, 73, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.polynomial 93, [23, 20, 50, 26, 51], ⟨569, false, (378047/1000000)⟩⟩, ⟨.polynomial 186, [52, 4, 3, 32, 20], ⟨268, true, (168173/1000000)⟩⟩, ⟨.polynomial 165, [50, 29, 18, 30, 26], ⟨346, true, (213453/1000000)⟩⟩, ⟨.polynomial 187, [0, 6, 51, 34, 22], ⟨368, true, (138437/1000000)⟩⟩, ⟨.polynomial 145, [52, 30, 51, 32, 25], ⟨169, true, (63177/200000)⟩⟩, ⟨.polynomial 188, [21, 36, 1, 32, 26], ⟨678, true, (118707/500000)⟩⟩, ⟨.polynomial 189, [54, 0, 22, 9, 30], ⟨368, true, (70951/500000)⟩⟩, ⟨.polynomial 190, [7, 10, 38, 16, 26], ⟨568, true, (86899/250000)⟩⟩]
def state118 : List Endpoint := [⟨568, true, (86899/250000)⟩, ⟨368, true, (70951/500000)⟩, ⟨678, true, (118707/500000)⟩, ⟨169, true, (63177/200000)⟩, ⟨368, true, (138437/1000000)⟩, ⟨346, true, (213453/1000000)⟩, ⟨268, true, (168173/1000000)⟩, ⟨569, false, (378047/1000000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 191, [39, 3, 34, 11, 27], ⟨689, true, (14949/40000)⟩⟩, ⟨.polynomial 191, [28, 31, 40, 4, 35], ⟨168, false, (48691/250000)⟩⟩, ⟨.polynomial 94, [48, 59, 64, 24, 52], ⟨457, true, (17681/125000)⟩⟩, ⟨.polynomial 192, [0, 36, 57, 55, 29], ⟨579, true, (51559/500000)⟩⟩, ⟨.polynomial 193, [18, 43, 64, 19, 2], ⟨48, true, (221671/500000)⟩⟩, ⟨.polynomial 194, [66, 21, 17, 58, 42], ⟨59, true, (78441/500000)⟩⟩, ⟨.polynomial 195, [27, 5, 15, 24, 48], ⟨289, true, (387439/500000)⟩⟩, ⟨.polynomial 25, [28, 58, 0, 61, 45], ⟨279, true, (260323/1000000)⟩⟩]
def state119 : List Endpoint := [⟨279, true, (260323/1000000)⟩, ⟨289, true, (387439/500000)⟩, ⟨59, true, (78441/500000)⟩, ⟨48, true, (221671/500000)⟩, ⟨579, true, (51559/500000)⟩, ⟨457, true, (17681/125000)⟩, ⟨168, false, (48691/250000)⟩, ⟨689, true, (14949/40000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 25, [29, 59, 1, 62, 28], ⟨489, true, (223/500)⟩⟩, ⟨.polynomial 196, [18, 60, 1, 8, 56], ⟨679, true, (28299/200000)⟩⟩, ⟨.polynomial 197, [50, 0, 64, 13, 52], ⟨179, true, (148529/1000000)⟩⟩, ⟨.polynomial 198, [50, 5, 10, 56, 2, 55, 53], ⟨58, true, (352137/500000)⟩⟩, ⟨.polynomial 29, [35, 72, 70, 7, 71, 0, 40], ⟨28, true, (499347/1000000)⟩⟩, ⟨.polynomial 29, [41, 62, 36, 73, 71, 8, 72], ⟨58, false, (25297/31250)⟩⟩, ⟨.polynomial 199, [4, 37, 68, 72, 48, 71, 40], ⟨259, true, (434841/1000000)⟩⟩, ⟨.polynomial 200, [54, 0, 14, 38, 6, 73, 57], ⟨258, true, (571249/1000000)⟩⟩]
def state120 : List Endpoint := [⟨258, true, (571249/1000000)⟩, ⟨259, true, (434841/1000000)⟩, ⟨58, false, (25297/31250)⟩, ⟨28, true, (499347/1000000)⟩, ⟨58, true, (352137/500000)⟩, ⟨179, true, (148529/1000000)⟩, ⟨679, true, (28299/200000)⟩, ⟨489, true, (223/500)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨258, true, (571249/1000000)⟩, ⟨58, false, (25297/31250)⟩, ⟨28, true, (499347/1000000)⟩, ⟨179, true, (148529/1000000)⟩, ⟨489, true, (223/500)⟩, ⟨48, true, (221671/500000)⟩, ⟨579, true, (51559/500000)⟩, ⟨457, true, (17681/125000)⟩, ⟨568, true, (86899/250000)⟩, ⟨368, true, (70951/500000)⟩, ⟨169, true, (63177/200000)⟩, ⟨268, true, (168173/1000000)⟩, ⟨569, false, (378047/1000000)⟩, ⟨126, true, (238329/1000000)⟩, ⟨15, true, (13363/100000)⟩, ⟨18, true, (226717/1000000)⟩, ⟨148, true, (81957/200000)⟩, ⟨156, true, (213707/500000)⟩, ⟨125, true, (50653/100000)⟩, ⟨249, true, (163063/200000)⟩, ⟨17, true, (25693/200000)⟩, ⟨146, false, (390209/1000000)⟩, ⟨346, false, (15193/62500)⟩, ⟨469, true, (490239/1000000)⟩, ⟨468, true, (53191/250000)⟩, ⟨149, true, (87033/250000)⟩, ⟨248, true, (243917/1000000)⟩, ⟨89, false, (159997/200000)⟩, ⟨289, false, (213627/250000)⟩, ⟨127, false, (2048852221/5000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 2, 3, 5, 7, 11, 12, 13, 16, 17, 19, 22, 23, 26, 29, 30, 31, 33, 35, 37, 41, 43, 45, 50, 55, 56, 57, 59, 63, 64, 67, 68, 71, 72, 76, 77, 78, 79] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 201, [16, 32, 4, 33, 25, 9, 22], ⟨189, true, (849/1600)⟩⟩, ⟨.polynomial 202, [28, 22, 16, 24, 36, 25, 0], ⟨46, false, (341539/1000000)⟩⟩, ⟨.polynomial 203, [32, 19, 1, 33, 5, 10, 14], ⟨178, true, (372243/1000000)⟩⟩, ⟨.polynomial 204, [27, 39, 37, 10, 8, 34, 1], ⟨578, true, (217171/1000000)⟩⟩, ⟨.polynomial 205, [19, 10, 3, 40, 39, 0, 31], ⟨157, true, (29039/250000)⟩⟩, ⟨.polynomial 206, [33, 26, 31, 15, 9, 18, 24], ⟨168, false, (46023/250000)⟩⟩, ⟨.polynomial 207, [7, 35, 6, 26, 8, 1, 3], ⟨25, false, (67269/125000)⟩⟩, ⟨.polynomial 208, [25, 41, 21, 18, 44, 15, 1], ⟨25, true, (553563/1000000)⟩⟩]
def state121 : List Endpoint := [⟨25, true, (553563/1000000)⟩, ⟨25, false, (67269/125000)⟩, ⟨168, false, (46023/250000)⟩, ⟨157, true, (29039/250000)⟩, ⟨578, true, (217171/1000000)⟩, ⟨178, true, (372243/1000000)⟩, ⟨46, false, (341539/1000000)⟩, ⟨189, true, (849/1600)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  exact false_of_endpoints (index := areaIndex (0,2,5))
    (l := 0) (u := 1) (low := (553563/1000000)) (high := (67269/125000))
    hstate121 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(7818/15625),true⟩)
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
  have hbox := BoundsRpmmmppmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmml
