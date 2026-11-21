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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmmh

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

def splitBox : Box := [((31/251),(31657/55000)), ((31/251),(106147/200000)), ((93853/200000),(220/251)), ((23343/55000),(220/251)), ((446607/1000000),(220/251)), ((23343/55000),(220/251)), ((56653/200000),(36681/50000)), ((31/251),(237349/500000)), ((7818/15625),(73863/100000)), ((258709/500000),(220/251)), ((325077/500000),1), ((31/251),(136937/250000)), ((31/251),(127613/250000)), ((367693/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-51124504051/215703125000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((3592714109967/62750000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((38340672219/490234375000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((67441583/787512500))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-193135849421/862812500000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4043345609967/62750000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2675798801287/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (21819480767/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (1475182/3921875)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10505929807/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (32934344514301/54141484375000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (193135849421/862812500000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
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
    cap_seed hs (4,7,8) true (1475523/3921875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((1475523/3921875))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (1475182/3921875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((1475182/3921875))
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
    cap_seed hs (2,1,9) false (28716958931/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((28716958931/55000000000))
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
    cap_seed hs (2,5,1) true (10505929807/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10505929807/12600200000))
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
    cap_seed hs (2,4,7) true (32934344514301/54141484375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((32934344514301/54141484375000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,1,7) false (193135849421/862812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-193135849421/862812500000))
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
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
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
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
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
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
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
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
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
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
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 65, 39], ⟨125, true, (102461/250000)⟩⟩, ⟨.polynomial 1, [105, 90, 103, 99, 31], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [102, 92, 101, 93, 33], ⟨89, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [106, 67, 105, 73, 23], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [81, 74, 80, 75, 18], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [78, 71, 75, 74, 26], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [104, 64, 101, 66, 34], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 7, [102, 63, 101, 0, 34], ⟨389, true, (63177/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (63177/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨89, true, (125347/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (102461/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 57, 64, 63, 16], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [4, 49, 79, 67, 22], ⟨248, true, (111953/1000000)⟩⟩, ⟨.polynomial 10, [69, 50, 68, 52, 23], ⟨148, true, (10821/62500)⟩⟩, ⟨.polynomial 11, [109, 79, 98, 91, 41], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [110, 50, 101, 68, 24], ⟨59, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [115, 55, 96, 87, 28], ⟨14, true, (125291/1000000)⟩⟩, ⟨.polynomial 14, [12, 52, 97, 71, 22], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [111, 83, 102, 93, 26], ⟨27, true, (137963/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (137963/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (125291/1000000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (10821/62500)⟩, ⟨248, true, (111953/1000000)⟩, ⟨356, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 48, 77, 57, 20], ⟨279, true, (137931/1000000)⟩⟩, ⟨.polynomial 17, [112, 57, 14, 75, 24], ⟨48, true, (129707/1000000)⟩⟩, ⟨.polynomial 18, [14, 60, 101, 88, 42], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 19, [77, 6, 59, 117, 11, 112, 32], ⟨58, true, (286019/1000000)⟩⟩, ⟨.polynomial 20, [62, 121, 1, 112, 90, 106, 40], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 21, [11, 0, 61, 122, 91, 102, 35], ⟨46, true, (117933/1000000)⟩⟩, ⟨.polynomial 22, [97, 103, 91, 4, 95, 2, 51], ⟨456, true, (4517/40000)⟩⟩, ⟨.polynomial 23, [78, 91, 74, 22, 77, 92, 46], ⟨167, true, (96563/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (96563/1000000)⟩, ⟨456, true, (4517/40000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨69, true, (719/6250)⟩, ⟨58, true, (286019/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨48, true, (129707/1000000)⟩, ⟨279, true, (137931/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 90, 73, 23, 76, 93, 47], ⟨169, true, (7471/62500)⟩⟩, ⟨.polynomial 25, [57, 100, 65, 93, 66, 92, 41], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 26, [12, 14, 69, 124, 111, 86, 38], ⟨47, true, (105487/1000000)⟩⟩, ⟨.polynomial 27, [113, 20, 108, 84, 111, 18, 54], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 28, [18, 77, 68, 107, 98, 78, 42], ⟨346, true, (57559/500000)⟩⟩, ⟨.polynomial 29, [77, 67, 61, 86, 21, 68, 31], ⟨379, true, (50601/500000)⟩⟩, ⟨.polynomial 30, [104, 62, 72, 91, 11, 4, 48], ⟨178, true, (146959/1000000)⟩⟩, ⟨.polynomial 31, [129, 64, 16, 1, 29, 66, 43], ⟨79, true, (48671/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨379, true, (50601/500000)⟩, ⟨346, true, (57559/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (105487/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (7471/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨346, true, (57559/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (105487/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (7471/62500)⟩, ⟨167, true, (96563/1000000)⟩, ⟨456, true, (4517/40000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨279, true, (137931/1000000)⟩, ⟨27, true, (137963/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (125291/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (10821/62500)⟩, ⟨248, true, (111953/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨125, false, (10505929807/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (32934344514301/54141484375000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (193135849421/862812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 87, 89, 90, 91, 92, 93, 94, 95, 97, 100, 101, 102, 104, 105, 106, 109, 110, 111, 113, 114, 115, 117, 119, 120, 127, 129, 130, 133, 134, 136] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 48, 66, 51, 19, 49, 23], ⟨379, true, (1511/12500)⟩⟩, ⟨.polynomial 33, [95, 10, 81], ⟨24, true, (303933/1000000)⟩⟩, ⟨.polynomial 34, [14, 91, 78], ⟨25, true, (323963/1000000)⟩⟩, ⟨.polynomial 35, [7, 92, 64], ⟨45, true, (291487/1000000)⟩⟩, ⟨.polynomial 36, [8, 4, 60], ⟨49, true, (295829/1000000)⟩⟩, ⟨.polynomial 37, [89, 82, 23], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 38, [86, 83, 14], ⟨245, true, (11957/40000)⟩⟩, ⟨.polynomial 39, [83, 18, 58], ⟨259, true, (323931/1000000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (323931/1000000)⟩, ⟨245, true, (11957/40000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨49, true, (295829/1000000)⟩, ⟨45, true, (291487/1000000)⟩, ⟨25, true, (323963/1000000)⟩, ⟨24, true, (303933/1000000)⟩, ⟨379, true, (1511/12500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [23, 7, 59], ⟨359, true, (345023/1000000)⟩⟩, ⟨.polynomial 41, [76, 74, 16], ⟨137, true, (282563/1000000)⟩⟩, ⟨.polynomial 42, [77, 74, 13], ⟨138, true, (143033/500000)⟩⟩, ⟨.polynomial 43, [78, 74, 17], ⟨139, true, (4774/15625)⟩⟩, ⟨.polynomial 44, [17, 68, 60], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 45, [68, 66, 20], ⟨156, true, (282563/1000000)⟩⟩, ⟨.polynomial 46, [69, 66, 15], ⟨158, true, (332959/1000000)⟩⟩, ⟨.polynomial 47, [98, 52], ⟨234, true, (113099/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (113099/1000000)⟩, ⟨158, true, (332959/1000000)⟩, ⟨156, true, (282563/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (4774/15625)⟩, ⟨138, true, (143033/500000)⟩, ⟨137, true, (282563/1000000)⟩, ⟨359, true, (345023/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [29], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 49, [79], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 50, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [66, 99, 28, 113, 65, 61], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 100, 29, 114, 111, 102, 89], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 97, 110, 33, 114, 15], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 95, 107, 116, 18, 15, 82], ⟨456, true, (31747/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 96, 108, 117, 27, 102, 28], ⟨467, true, (66133/500000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (66133/500000)⟩, ⟨456, true, (31747/200000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [69, 97, 109, 118, 19, 102, 11], ⟨469, true, (71239/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 43, 115, 117, 112, 13, 79], ⟨169, true, (160653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 5, 111, 118, 40, 96, 42], ⟨146, true, (91327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 6, 112, 119, 115, 17, 28], ⟨167, true, (6663/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 89, 117, 32, 115, 85, 82], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 82, 115, 118, 120, 48, 8], ⟨378, true, (143057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [70, 93, 50, 114, 102, 0, 78], ⟨678, true, (12469/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 8, 108, 111, 126, 45, 44], ⟨16, true, (99351/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (99351/1000000)⟩, ⟨678, true, (12469/100000)⟩, ⟨378, true, (143057/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (6663/50000)⟩, ⟨146, true, (91327/500000)⟩, ⟨169, true, (160653/1000000)⟩, ⟨469, true, (71239/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 9, 109, 112, 110, 24], ⟨269, true, (137199/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 88, 108, 109, 17, 104, 103], ⟨347, true, (150617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 7, 101, 36, 130, 32, 129], ⟨26, true, (120207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 91, 34, 1, 18, 49, 122], ⟨17, true, (12417/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [67, 22, 103, 54, 17, 63], ⟨456, false, (427603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 92, 27, 15, 133, 34, 132], ⟨27, true, (167457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [67, 41, 17, 105, 37, 9, 86], ⟨679, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [67, 13, 102, 106, 107, 30], ⟨356, true, (70021/500000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (167457/1000000)⟩, ⟨456, false, (427603/1000000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨347, true, (150617/1000000)⟩, ⟨269, true, (137199/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (167457/1000000)⟩, ⟨456, false, (427603/1000000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨269, true, (137199/1000000)⟩, ⟨16, true, (99351/1000000)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (6663/50000)⟩, ⟨169, true, (160653/1000000)⟩, ⟨469, true, (71239/200000)⟩, ⟨467, true, (66133/500000)⟩, ⟨456, true, (31747/200000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, true, (332959/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (4774/15625)⟩, ⟨138, true, (143033/500000)⟩, ⟨379, true, (1511/12500)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (117933/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨148, true, (10821/62500)⟩, ⟨248, true, (111953/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 39, 43, 49, 50, 53, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 107, 108, 109, 110, 111, 113, 114, 116, 117, 118, 120, 121, 122, 124, 125, 127, 129, 130, 132, 133, 135, 136] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [39, 11, 69, 70, 72, 29, 21], ⟨468, true, (130269/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [40, 12, 70, 71, 32, 21, 58], ⟨568, true, (42159/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [41, 13, 71, 72, 42, 35], ⟨569, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 65, 67, 70, 29, 90, 10], ⟨67, true, (6569/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 5, 62, 64, 70, 3, 25], ⟨478, true, (128713/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [37, 61, 63, 64, 76, 28, 27], ⟨137, true, (6869/20000)⟩⟩, ⟨.polynomial 51, [85, 61], ⟨49, true, (322933/1000000)⟩⟩, ⟨.polynomial 52, [96, 58], ⟨58, true, (391489/1000000)⟩⟩]
def state9 : List Endpoint := [⟨58, true, (391489/1000000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (6869/20000)⟩, ⟨478, true, (128713/1000000)⟩, ⟨67, true, (6569/50000)⟩, ⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨468, true, (130269/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [13, 34, 88], ⟨24, true, (16557/50000)⟩⟩, ⟨.polynomial 54, [11, 95, 86], ⟨25, true, (353457/1000000)⟩⟩, ⟨.polynomial 55, [98, 94, 26], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 56, [97, 7, 71], ⟨56, true, (15869/50000)⟩⟩, ⟨.polynomial 57, [95, 90, 12], ⟨235, true, (163021/500000)⟩⟩, ⟨.polynomial 58, [96, 19, 82], ⟨239, true, (323199/1000000)⟩⟩, ⟨.polynomial 59, [94, 92, 28], ⟨245, true, (68947/200000)⟩⟩, ⟨.polynomial 60, [95, 91, 28], ⟨247, true, (159133/500000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (159133/500000)⟩, ⟨245, true, (68947/200000)⟩, ⟨239, true, (323199/1000000)⟩, ⟨235, true, (163021/500000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (353457/1000000)⟩, ⟨24, true, (16557/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [94, 91, 14], ⟨258, true, (88659/250000)⟩⟩, ⟨.polynomial 62, [93, 92, 25], ⟨278, true, (31069/100000)⟩⟩, ⟨.polynomial 63, [33, 42, 76], ⟨359, true, (87541/250000)⟩⟩, ⟨.polynomial 64, [89, 35, 44], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 65, [90, 89, 31], ⟨139, true, (346653/1000000)⟩⟩, ⟨.polynomial 66, [85, 84, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 67, [17, 85, 78], ⟨489, true, (314713/1000000)⟩⟩, ⟨.polynomial 68, [85, 83, 33], ⟨156, true, (15963/50000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (15963/50000)⟩, ⟨489, true, (314713/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [84, 82, 25], ⟨569, true, (71833/250000)⟩⟩, ⟨.polynomial 1, [116, 53, 115, 114, 79], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [17, 53, 116, 105, 72], ⟨29, true, (115653/1000000)⟩⟩, ⟨.polynomial 4, [109, 106, 13, 57, 70], ⟨234, true, (57459/500000)⟩⟩, ⟨.polynomial 70, [102, 8, 100, 99, 47], ⟨358, true, (71407/500000)⟩⟩, ⟨.polynomial 8, [100, 98, 10, 99, 68], ⟨356, true, (28147/200000)⟩⟩, ⟨.polynomial 71, [2, 96, 15, 102, 48], ⟨248, true, (69849/500000)⟩⟩, ⟨.polynomial 72, [15, 8, 0, 94, 76], ⟨478, true, (64549/500000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (64549/500000)⟩, ⟨248, true, (69849/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨234, true, (57459/500000)⟩, ⟨29, true, (115653/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨569, true, (71833/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [105, 98, 104, 100, 50], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 11, [122, 110, 119, 20, 87], ⟨357, true, (137483/1000000)⟩⟩, ⟨.polynomial 74, [105, 100, 5, 102, 68], ⟨345, true, (124369/1000000)⟩⟩, ⟨.polynomial 13, [125, 13, 120, 116, 79], ⟨14, true, (32439/250000)⟩⟩, ⟨.polynomial 14, [10, 97, 121, 107, 75], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 75, [117, 12, 115, 49, 40], ⟨269, true, (139961/1000000)⟩⟩, ⟨.polynomial 16, [22, 94, 20, 101, 74], ⟨279, true, (155471/1000000)⟩⟩, ⟨.polynomial 18, [12, 17, 124, 118, 88], ⟨129, true, (23759/200000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (23759/200000)⟩, ⟨279, true, (155471/1000000)⟩, ⟨269, true, (139961/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨129, true, (23759/200000)⟩, ⟨279, true, (155471/1000000)⟩, ⟨269, true, (139961/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨478, true, (64549/500000)⟩, ⟨248, true, (69849/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (15963/50000)⟩, ⟨489, true, (314713/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩, ⟨247, true, (159133/500000)⟩, ⟨245, true, (68947/200000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (353457/1000000)⟩, ⟨58, true, (391489/1000000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (6869/20000)⟩, ⟨67, true, (6569/50000)⟩, ⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨468, true, (130269/1000000)⟩, ⟨27, true, (167457/1000000)⟩, ⟨17, true, (12417/125000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨16, true, (99351/1000000)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨379, true, (1511/12500)⟩, ⟨46, true, (117933/1000000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 42, 44, 45, 47, 48, 49, 56, 57, 58, 59, 64, 66, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [15, 35, 0, 44, 85, 36, 57], ⟨69, true, (2727/20000)⟩⟩, ⟨.polynomial 21, [10, 0, 15, 36, 86, 91, 55], ⟨46, true, (138529/1000000)⟩⟩, ⟨.polynomial 76, [71, 95, 18, 25, 20, 38, 54], ⟨69, true, (87541/500000)⟩⟩, ⟨.polynomial 77, [77, 92, 14, 89, 83, 87, 44], ⟨268, true, (99933/1000000)⟩⟩, ⟨.polynomial 26, [8, 10, 76, 98, 38, 9, 56], ⟨47, true, (27021/250000)⟩⟩, ⟨.polynomial 28, [14, 82, 19, 94, 90, 44, 59], ⟨346, true, (141701/1000000)⟩⟩, ⟨.polynomial 78, [89, 20, 25, 79, 26, 77, 62], ⟨578, true, (51993/500000)⟩⟩, ⟨.polynomial 79, [81, 35, 18, 79, 87, 77, 48], ⟨178, true, (3521/20000)⟩⟩]
def state14 : List Endpoint := [⟨178, true, (3521/20000)⟩, ⟨578, true, (51993/500000)⟩, ⟨346, true, (141701/1000000)⟩, ⟨47, true, (27021/250000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (87541/500000)⟩, ⟨46, true, (138529/1000000)⟩, ⟨69, true, (2727/20000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [87, 98, 11, 47, 20, 39, 70], ⟨168, true, (1703/15625)⟩⟩, ⟨.polynomial 81, [14, 0, 85, 48, 88, 41, 51], ⟨568, true, (189879/1000000)⟩⟩, ⟨.polynomial 31, [104, 48, 13, 53, 22, 77, 62], ⟨79, true, (59931/500000)⟩⟩, ⟨.polynomial 32, [90, 77, 28, 78, 22, 49, 57], ⟨379, true, (131461/1000000)⟩⟩, ⟨.polynomial 33, [47, 10, 98], ⟨24, true, (43967/125000)⟩⟩, ⟨.polynomial 82, [106, 11, 7], ⟨34, true, (37323/100000)⟩⟩, ⟨.polynomial 83, [107, 11, 91], ⟨39, true, (180541/500000)⟩⟩, ⟨.polynomial 35, [10, 107, 90], ⟨45, true, (73521/250000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (73521/250000)⟩, ⟨39, true, (180541/500000)⟩, ⟨34, true, (37323/100000)⟩, ⟨24, true, (43967/125000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨79, true, (59931/500000)⟩, ⟨568, true, (189879/1000000)⟩, ⟨168, true, (1703/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [105, 100, 26], ⟨235, true, (65347/200000)⟩⟩, ⟨.polynomial 84, [106, 19, 94], ⟨239, true, (325961/1000000)⟩⟩, ⟨.polynomial 85, [102, 14, 8], ⟨258, true, (95703/250000)⟩⟩, ⟨.polynomial 86, [101, 15, 56], ⟨278, true, (317623/1000000)⟩⟩, ⟨.polynomial 40, [26, 8, 87], ⟨359, true, (45243/125000)⟩⟩, ⟨.polynomial 42, [99, 60, 12], ⟨138, true, (320061/1000000)⟩⟩, ⟨.polynomial 44, [30, 93, 88], ⟨489, true, (157549/500000)⟩⟩, ⟨.polynomial 46, [93, 16, 15], ⟨158, true, (93259/250000)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (93259/250000)⟩, ⟨489, true, (157549/500000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨278, true, (317623/1000000)⟩, ⟨258, true, (95703/250000)⟩, ⟨239, true, (325961/1000000)⟩, ⟨235, true, (65347/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [17, 91, 90], ⟨589, true, (144993/500000)⟩⟩, ⟨.polynomial 48, [28], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 50, [31], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [92, 113, 25, 62, 51, 115, 107], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [92, 111, 120, 61, 122, 11], ⟨357, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [93, 112, 121, 62, 55, 10], ⟨578, true, (52181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 26, 120, 65, 14, 52, 104], ⟨456, true, (2113/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 27, 121, 66, 35, 118, 38], ⟨146, true, (97653/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (97653/500000)⟩, ⟨456, true, (2113/12500)⟩, ⟨578, true, (52181/500000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (144993/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 28, 122, 67, 27, 53, 40], ⟨467, true, (146663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [96, 29, 123, 68, 60, 118, 10], ⟨469, true, (75611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 30, 124, 69, 23, 35, 100], ⟨679, true, (53923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [97, 45, 58, 128, 126, 51, 104], ⟨169, true, (11553/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [97, 8, 126, 129, 70, 64, 28], ⟨167, true, (152377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 112, 129, 32, 128, 52, 106], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [78, 106, 67, 130, 24, 43, 32], ⟨347, true, (41459/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [79, 107, 68, 131, 63, 50, 11], ⟨378, true, (77299/500000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (77299/500000)⟩, ⟨347, true, (41459/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152377/1000000)⟩, ⟨169, true, (11553/62500)⟩, ⟨679, true, (53923/500000)⟩, ⟨469, true, (75611/200000)⟩, ⟨467, true, (146663/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨378, true, (77299/500000)⟩, ⟨347, true, (41459/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152377/1000000)⟩, ⟨169, true, (11553/62500)⟩, ⟨679, true, (53923/500000)⟩, ⟨469, true, (75611/200000)⟩, ⟨467, true, (146663/1000000)⟩, ⟨146, true, (97653/500000)⟩, ⟨456, true, (2113/12500)⟩, ⟨578, true, (52181/500000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (144993/500000)⟩, ⟨158, true, (93259/250000)⟩, ⟨489, true, (157549/500000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨278, true, (317623/1000000)⟩, ⟨239, true, (325961/1000000)⟩, ⟨39, true, (180541/500000)⟩, ⟨24, true, (43967/125000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨168, true, (1703/15625)⟩, ⟨346, true, (141701/1000000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (87541/500000)⟩, ⟨46, true, (138529/1000000)⟩, ⟨269, true, (139961/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (32439/250000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (69849/500000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨156, true, (15963/50000)⟩, ⟨139, true, (346653/1000000)⟩, ⟨56, true, (15869/50000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (353457/1000000)⟩, ⟨137, true, (6869/20000)⟩, ⟨569, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 31, 34, 36, 37, 38, 42, 43, 44, 45, 47, 49, 50, 51, 53, 56, 63, 64, 65, 68, 70, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [59, 76, 30, 88, 20, 0, 65], ⟨678, true, (4131/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 10, 84, 86, 95, 33, 32], ⟨16, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [48, 10, 79, 28, 97, 25, 96], ⟨26, true, (126373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 73, 27, 4, 17, 35, 93], ⟨17, true, (100479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 42, 81, 40, 49, 56], ⟨456, false, (416159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 74, 48, 16, 100, 47, 99], ⟨27, true, (195159/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [59, 10, 82, 83, 84, 25], ⟨356, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [60, 11, 83, 84, 86, 41, 24], ⟨468, true, (69607/500000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (69607/500000)⟩, ⟨356, true, (71161/500000)⟩, ⟨27, true, (195159/1000000)⟩, ⟨456, false, (416159/1000000)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (126373/1000000)⟩, ⟨16, true, (99989/1000000)⟩, ⟨678, true, (4131/31250)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [61, 12, 84, 85, 21, 76], ⟨156, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [62, 13, 85, 86, 46, 25, 24], ⟨568, true, (2421/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 79, 81, 84, 39, 50, 8], ⟨67, true, (141341/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 14, 78, 80, 44, 91, 37], ⟨347, true, (2143/12500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [56, 17, 78, 79, 85, 4, 29], ⟨478, true, (33503/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [60, 78, 79, 23, 106, 54, 35], ⟨37, true, (91253/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 79, 80, 24, 92, 32, 53], ⟨137, true, (374273/1000000)⟩⟩, ⟨.polynomial 55, [107, 104, 27], ⟨38, true, (38431/125000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (38431/125000)⟩, ⟨137, true, (374273/1000000)⟩, ⟨37, true, (91253/250000)⟩, ⟨478, true, (33503/250000)⟩, ⟨347, true, (2143/12500)⟩, ⟨67, true, (141341/1000000)⟩, ⟨568, true, (2421/12500)⟩, ⟨156, false, (627057/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [107, 5, 83], ⟨56, true, (327341/1000000)⟩⟩, ⟨.polynomial 57, [105, 100, 10], ⟨235, true, (164161/500000)⟩⟩, ⟨.polynomial 59, [103, 101, 27], ⟨245, true, (2219/6250)⟩⟩, ⟨.polynomial 60, [104, 100, 26], ⟨247, true, (332663/1000000)⟩⟩, ⟨.polynomial 61, [103, 47, 10], ⟨258, true, (386613/1000000)⟩⟩, ⟨.polynomial 62, [102, 48, 20], ⟨278, true, (2601/8000)⟩⟩, ⟨.polynomial 88, [48, 99, 30], ⟨134, true, (430007/1000000)⟩⟩, ⟨.polynomial 63, [34, 47, 89], ⟨359, true, (181019/500000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (181019/500000)⟩, ⟨134, true, (430007/1000000)⟩, ⟨278, true, (2601/8000)⟩, ⟨258, true, (386613/1000000)⟩, ⟨247, true, (332663/1000000)⟩, ⟨245, true, (2219/6250)⟩, ⟨235, true, (164161/500000)⟩, ⟨56, true, (327341/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨359, true, (181019/500000)⟩, ⟨134, true, (430007/1000000)⟩, ⟨278, true, (2601/8000)⟩, ⟨258, true, (386613/1000000)⟩, ⟨247, true, (332663/1000000)⟩, ⟨245, true, (2219/6250)⟩, ⟨235, true, (164161/500000)⟩, ⟨56, true, (327341/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (374273/1000000)⟩, ⟨37, true, (91253/250000)⟩, ⟨478, true, (33503/250000)⟩, ⟨347, true, (2143/12500)⟩, ⟨568, true, (2421/12500)⟩, ⟨468, true, (69607/500000)⟩, ⟨27, true, (195159/1000000)⟩, ⟨456, false, (416159/1000000)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (126373/1000000)⟩, ⟨16, true, (99989/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152377/1000000)⟩, ⟨169, true, (11553/62500)⟩, ⟨679, true, (53923/500000)⟩, ⟨469, true, (75611/200000)⟩, ⟨146, true, (97653/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨239, true, (325961/1000000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨168, true, (1703/15625)⟩, ⟨69, true, (87541/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨248, true, (69849/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 32, 36, 37, 45, 48, 49, 52, 55, 57, 59, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [65, 26, 30], ⟨138, true, (4043/12500)⟩⟩, ⟨.polynomial 65, [66, 65, 23], ⟨139, true, (11589/31250)⟩⟩, ⟨.polynomial 66, [61, 60, 22], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 67, [14, 61, 56], ⟨489, true, (80003/250000)⟩⟩, ⟨.polynomial 68, [61, 59, 25], ⟨156, true, (338377/1000000)⟩⟩, ⟨.polynomial 69, [60, 59, 28], ⟨569, true, (146923/500000)⟩⟩, ⟨.polynomial 1, [88, 38, 87, 86, 57], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [81, 78, 35, 41, 51], ⟨234, true, (125589/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (125589/1000000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (146923/500000)⟩, ⟨156, true, (338377/1000000)⟩, ⟨489, true, (80003/250000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (11589/31250)⟩, ⟨138, true, (4043/12500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [41, 7, 75, 74, 44], ⟨358, true, (145309/1000000)⟩⟩, ⟨.polynomial 8, [75, 73, 9, 74, 51], ⟨356, true, (28467/200000)⟩⟩, ⟨.polynomial 71, [2, 71, 15, 77, 45], ⟨248, true, (146073/1000000)⟩⟩, ⟨.polynomial 72, [15, 7, 0, 69, 57], ⟨478, true, (27391/200000)⟩⟩, ⟨.polynomial 73, [13, 73, 79, 75, 47], ⟨148, true, (107741/500000)⟩⟩, ⟨.polynomial 11, [93, 82, 91, 19, 64], ⟨357, true, (137791/1000000)⟩⟩, ⟨.polynomial 74, [80, 75, 5, 77, 52], ⟨345, true, (62599/500000)⟩⟩, ⟨.polynomial 13, [96, 12, 92, 88, 60], ⟨14, true, (65179/500000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (65179/500000)⟩, ⟨345, true, (62599/500000)⟩, ⟨357, true, (137791/1000000)⟩, ⟨148, true, (107741/500000)⟩, ⟨478, true, (27391/200000)⟩, ⟨248, true, (146073/1000000)⟩, ⟨356, true, (28467/200000)⟩, ⟨358, true, (145309/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [9, 72, 93, 82, 58], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 75, [89, 11, 87, 41, 33], ⟨269, true, (150151/1000000)⟩⟩, ⟨.polynomial 16, [22, 71, 20, 76, 58], ⟨279, true, (81299/500000)⟩⟩, ⟨.polynomial 21, [8, 50, 15, 37, 90, 95, 63], ⟨46, true, (74477/500000)⟩⟩, ⟨.polynomial 76, [76, 99, 18, 27, 20, 39, 47], ⟨69, true, (94927/500000)⟩⟩, ⟨.polynomial 77, [82, 96, 12, 93, 88, 91, 56], ⟨268, true, (100691/1000000)⟩⟩, ⟨.polynomial 26, [6, 8, 81, 102, 39, 7, 49], ⟨47, true, (108589/1000000)⟩⟩, ⟨.polynomial 28, [12, 87, 19, 98, 94, 49, 67], ⟨346, true, (29123/200000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (29123/200000)⟩, ⟨47, true, (108589/1000000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94927/500000)⟩, ⟨46, true, (74477/500000)⟩, ⟨279, true, (81299/500000)⟩, ⟨269, true, (150151/1000000)⟩, ⟨15, true, (10811/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [93, 20, 26, 84, 27, 82, 70], ⟨578, true, (109473/1000000)⟩⟩, ⟨.polynomial 79, [86, 34, 16, 84, 92, 82, 60], ⟨178, true, (2909/15625)⟩⟩, ⟨.polynomial 80, [92, 102, 9, 52, 19, 39, 75], ⟨168, true, (22501/200000)⟩⟩, ⟨.polynomial 81, [12, 0, 90, 53, 93, 41, 63], ⟨568, true, (50133/250000)⟩⟩, ⟨.polynomial 89, [15, 92, 27, 52, 95, 50, 64], ⟨689, true, (13827/62500)⟩⟩, ⟨.polynomial 31, [109, 49, 12, 58, 22, 83, 56], ⟨79, true, (123969/1000000)⟩⟩, ⟨.polynomial 32, [96, 83, 29, 84, 21, 50, 68], ⟨379, true, (418/3125)⟩⟩, ⟨.polynomial 33, [49, 11, 103], ⟨24, true, (368327/1000000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (368327/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (13827/62500)⟩, ⟨568, true, (50133/250000)⟩, ⟨168, true, (22501/200000)⟩, ⟨178, true, (2909/15625)⟩, ⟨578, true, (109473/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [111, 11, 96], ⟨39, true, (187927/500000)⟩⟩, ⟨.polynomial 35, [10, 111, 95], ⟨45, true, (294589/1000000)⟩⟩, ⟨.polynomial 36, [11, 4, 92], ⟨49, true, (162779/500000)⟩⟩, ⟨.polynomial 37, [110, 105, 25], ⟨235, true, (65667/200000)⟩⟩, ⟨.polynomial 84, [111, 18, 100], ⟨239, true, (336151/1000000)⟩⟩, ⟨.polynomial 85, [107, 15, 9], ⟨258, true, (394223/1000000)⟩⟩, ⟨.polynomial 90, [14, 103, 63], ⟨134, true, (433921/1000000)⟩⟩, ⟨.polynomial 40, [25, 8, 93], ⟨359, true, (364551/1000000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (364551/1000000)⟩, ⟨134, true, (433921/1000000)⟩, ⟨258, true, (394223/1000000)⟩, ⟨239, true, (336151/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (162779/500000)⟩, ⟨45, true, (294589/1000000)⟩, ⟨39, true, (187927/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨359, true, (364551/1000000)⟩, ⟨134, true, (433921/1000000)⟩, ⟨258, true, (394223/1000000)⟩, ⟨239, true, (336151/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (162779/500000)⟩, ⟨45, true, (294589/1000000)⟩, ⟨39, true, (187927/500000)⟩, ⟨24, true, (368327/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (13827/62500)⟩, ⟨568, true, (50133/250000)⟩, ⟨168, true, (22501/200000)⟩, ⟨178, true, (2909/15625)⟩, ⟨578, true, (109473/1000000)⟩, ⟨346, true, (29123/200000)⟩, ⟨47, true, (108589/1000000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94927/500000)⟩, ⟨46, true, (74477/500000)⟩, ⟨279, true, (81299/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (65179/500000)⟩, ⟨345, true, (62599/500000)⟩, ⟨148, true, (107741/500000)⟩, ⟨478, true, (27391/200000)⟩, ⟨248, true, (146073/1000000)⟩, ⟨356, true, (28467/200000)⟩, ⟨156, true, (338377/1000000)⟩, ⟨139, true, (11589/31250)⟩, ⟨247, true, (332663/1000000)⟩, ⟨245, true, (2219/6250)⟩, ⟨56, true, (327341/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (374273/1000000)⟩, ⟨37, true, (91253/250000)⟩, ⟨347, true, (2143/12500)⟩, ⟨27, true, (195159/1000000)⟩, ⟨17, true, (100479/1000000)⟩, ⟨26, true, (126373/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 35, 38, 44, 45, 47, 48, 49, 50, 52, 55, 57, 58, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [72, 41, 13], ⟨138, true, (326953/1000000)⟩⟩, ⟨.polynomial 44, [27, 66, 61], ⟨489, true, (64591/200000)⟩⟩, ⟨.polynomial 48, [24], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (566079/1000000)⟩⟩, ⟨.polynomial 50, [28], ⟨135, false, (437401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 84, 25, 45, 39, 86, 79], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 82, 91, 44, 93, 10], ⟨357, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 25, 90, 47, 13, 39, 75], ⟨456, true, (171071/1000000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (171071/1000000)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨145, false, (566079/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨489, true, (64591/200000)⟩, ⟨138, true, (326953/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 26, 91, 48, 31, 88, 33], ⟨146, true, (98479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 27, 92, 49, 26, 40, 35], ⟨467, true, (37819/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 28, 93, 50, 15, 88, 8], ⟨469, true, (15349/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 29, 94, 51, 21, 32, 71], ⟨679, true, (109763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 40, 45, 98, 96, 42, 75], ⟨169, true, (98383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 6, 98, 49, 97, 43, 76], ⟨179, true, (1531/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 8, 97, 100, 53, 49, 28], ⟨167, true, (19989/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 7, 92, 94, 103, 38, 37], ⟨16, true, (100071/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (100071/1000000)⟩, ⟨167, true, (19989/125000)⟩, ⟨179, true, (1531/12500)⟩, ⟨169, true, (98383/500000)⟩, ⟨679, true, (109763/1000000)⟩, ⟨469, true, (15349/40000)⟩, ⟨467, true, (37819/250000)⟩, ⟨146, true, (98479/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [69, 81, 37, 47, 43, 14], ⟨478, true, (17259/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 8, 89, 33, 106, 25, 105], ⟨26, true, (128513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 83, 27, 55, 15, 41, 102], ⟨17, true, (50339/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 48, 91, 47, 61, 15], ⟨456, false, (4053/10000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 7, 91, 92, 93, 20], ⟨356, true, (71337/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [70, 8, 92, 93, 95, 46, 19], ⟨468, true, (70251/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [71, 9, 93, 94, 17, 85], ⟨156, false, (156613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 9, 88, 89, 1, 36, 34], ⟨678, true, (13603/100000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (13603/100000)⟩, ⟨156, false, (156613/250000)⟩, ⟨468, true, (70251/500000)⟩, ⟨356, true, (71337/500000)⟩, ⟨456, false, (4053/10000)⟩, ⟨17, true, (50339/500000)⟩, ⟨26, true, (128513/1000000)⟩, ⟨478, true, (17259/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 86, 88, 48, 25, 40], ⟨347, true, (8703/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 39, 40, 89, 58, 9, 108], ⟨67, true, (72951/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 86, 87, 41, 113, 60, 33], ⟨37, true, (185079/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 87, 88, 42, 100, 26, 57], ⟨137, true, (383171/1000000)⟩⟩, ⟨.polynomial 55, [114, 111, 22], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 56, [114, 3, 91], ⟨56, true, (165951/500000)⟩⟩, ⟨.polynomial 57, [112, 107, 9], ⟨235, true, (164337/500000)⟩⟩, ⟨.polynomial 59, [110, 108, 23], ⟨245, true, (357071/1000000)⟩⟩]
def state30 : List Endpoint := [⟨245, true, (357071/1000000)⟩, ⟨235, true, (164337/500000)⟩, ⟨56, true, (165951/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (383171/1000000)⟩, ⟨37, true, (185079/500000)⟩, ⟨67, true, (72951/500000)⟩, ⟨347, true, (8703/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨245, true, (357071/1000000)⟩, ⟨235, true, (164337/500000)⟩, ⟨56, true, (165951/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (383171/1000000)⟩, ⟨37, true, (185079/500000)⟩, ⟨347, true, (8703/50000)⟩, ⟨678, true, (13603/100000)⟩, ⟨468, true, (70251/500000)⟩, ⟨356, true, (71337/500000)⟩, ⟨456, false, (4053/10000)⟩, ⟨17, true, (50339/500000)⟩, ⟨26, true, (128513/1000000)⟩, ⟨478, true, (17259/125000)⟩, ⟨16, true, (100071/1000000)⟩, ⟨167, true, (19989/125000)⟩, ⟨179, true, (1531/12500)⟩, ⟨169, true, (98383/500000)⟩, ⟨679, true, (109763/1000000)⟩, ⟨469, true, (15349/40000)⟩, ⟨467, true, (37819/250000)⟩, ⟨146, true, (98479/500000)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨258, true, (394223/1000000)⟩, ⟨239, true, (336151/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨568, true, (50133/250000)⟩, ⟨168, true, (22501/200000)⟩, ⟨346, true, (29123/200000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94927/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (62599/500000)⟩, ⟨248, true, (146073/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 34, 35, 41, 44, 45, 48, 50, 51, 54, 56, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 60, [74, 70, 20], ⟨247, true, (84319/250000)⟩⟩, ⟨.polynomial 62, [71, 33, 8], ⟨278, true, (329721/1000000)⟩⟩, ⟨.polynomial 88, [33, 69, 23], ⟨134, true, (435573/1000000)⟩⟩, ⟨.polynomial 63, [25, 31, 59], ⟨359, true, (45569/125000)⟩⟩, ⟨.polynomial 64, [71, 27, 34], ⟨138, true, (20463/62500)⟩⟩, ⟨.polynomial 65, [72, 71, 22], ⟨139, true, (191383/500000)⟩⟩, ⟨.polynomial 66, [67, 66, 22], ⟨149, true, (964/3125)⟩⟩, ⟨.polynomial 67, [20, 67, 62], ⟨489, true, (40509/125000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (40509/125000)⟩, ⟨149, true, (964/3125)⟩, ⟨139, true, (191383/500000)⟩, ⟨138, true, (20463/62500)⟩, ⟨359, true, (45569/125000)⟩, ⟨134, true, (435573/1000000)⟩, ⟨278, true, (329721/1000000)⟩, ⟨247, true, (84319/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [67, 65, 23], ⟨156, true, (43239/125000)⟩⟩, ⟨.polynomial 69, [66, 65, 27], ⟨569, true, (295763/1000000)⟩⟩, ⟨.polynomial 4, [86, 83, 37, 46, 56], ⟨234, true, (64829/500000)⟩⟩, ⟨.polynomial 70, [46, 6, 80, 79, 49], ⟨358, true, (14637/100000)⟩⟩, ⟨.polynomial 71, [1, 75, 12, 81, 49], ⟨248, true, (147927/1000000)⟩⟩, ⟨.polynomial 72, [12, 5, 0, 73, 61], ⟨478, true, (140399/1000000)⟩⟩, ⟨.polynomial 73, [11, 77, 83, 79, 51], ⟨148, true, (108587/500000)⟩⟩, ⟨.polynomial 11, [97, 86, 95, 16, 68], ⟨357, true, (68919/500000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (68919/500000)⟩, ⟨148, true, (108587/500000)⟩, ⟨478, true, (140399/1000000)⟩, ⟨248, true, (147927/1000000)⟩, ⟨358, true, (14637/100000)⟩, ⟨234, true, (64829/500000)⟩, ⟨569, true, (295763/1000000)⟩, ⟨156, true, (43239/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [84, 79, 4, 81, 56], ⟨345, true, (125551/1000000)⟩⟩, ⟨.polynomial 13, [100, 10, 96, 92, 64], ⟨14, true, (65271/500000)⟩⟩, ⟨.polynomial 75, [92, 8, 90, 37, 28], ⟨269, true, (31183/200000)⟩⟩, ⟨.polynomial 16, [18, 74, 17, 79, 61], ⟨279, true, (82437/500000)⟩⟩, ⟨.polynomial 21, [7, 53, 12, 32, 93, 98, 66], ⟨46, true, (76597/500000)⟩⟩, ⟨.polynomial 76, [79, 102, 15, 23, 17, 35, 45], ⟨69, true, (196811/1000000)⟩⟩, ⟨.polynomial 77, [85, 99, 10, 96, 91, 94, 59], ⟨268, true, (50507/500000)⟩⟩, ⟨.polynomial 26, [5, 7, 84, 105, 34, 6, 47], ⟨47, true, (108797/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (108797/1000000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (196811/1000000)⟩, ⟨46, true, (76597/500000)⟩, ⟨279, true, (82437/500000)⟩, ⟨269, true, (31183/200000)⟩, ⟨14, true, (65271/500000)⟩, ⟨345, true, (125551/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [11, 90, 16, 101, 97, 47, 70], ⟨346, true, (73301/500000)⟩⟩, ⟨.polynomial 78, [96, 17, 23, 87, 51, 85, 73], ⟨578, true, (111199/1000000)⟩⟩, ⟨.polynomial 79, [89, 30, 14, 87, 95, 85, 63], ⟨178, true, (189203/1000000)⟩⟩, ⟨.polynomial 80, [95, 105, 61, 50, 52, 56, 78], ⟨168, true, (56703/500000)⟩⟩, ⟨.polynomial 81, [11, 0, 93, 51, 96, 36, 66], ⟨568, true, (2527/12500)⟩⟩, ⟨.polynomial 89, [14, 95, 24, 48, 98, 46, 67], ⟨689, true, (227643/1000000)⟩⟩, ⟨.polynomial 31, [112, 46, 64, 58, 55, 86, 54], ⟨79, true, (125189/1000000)⟩⟩, ⟨.polynomial 32, [99, 86, 26, 87, 19, 47, 71], ⟨379, true, (134533/1000000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (134533/1000000)⟩, ⟨79, true, (125189/1000000)⟩, ⟨689, true, (227643/1000000)⟩, ⟨568, true, (2527/12500)⟩, ⟨168, true, (56703/500000)⟩, ⟨178, true, (189203/1000000)⟩, ⟨578, true, (111199/1000000)⟩, ⟨346, true, (73301/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨379, true, (134533/1000000)⟩, ⟨79, true, (125189/1000000)⟩, ⟨689, true, (227643/1000000)⟩, ⟨568, true, (2527/12500)⟩, ⟨168, true, (56703/500000)⟩, ⟨178, true, (189203/1000000)⟩, ⟨578, true, (111199/1000000)⟩, ⟨346, true, (73301/500000)⟩, ⟨47, true, (108797/1000000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (196811/1000000)⟩, ⟨46, true, (76597/500000)⟩, ⟨279, true, (82437/500000)⟩, ⟨269, true, (31183/200000)⟩, ⟨14, true, (65271/500000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨357, true, (68919/500000)⟩, ⟨148, true, (108587/500000)⟩, ⟨478, true, (140399/1000000)⟩, ⟨248, true, (147927/1000000)⟩, ⟨156, true, (43239/125000)⟩, ⟨139, true, (191383/500000)⟩, ⟨247, true, (84319/250000)⟩, ⟨245, true, (357071/1000000)⟩, ⟨56, true, (165951/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (383171/1000000)⟩, ⟨37, true, (185079/500000)⟩, ⟨347, true, (8703/50000)⟩, ⟨356, true, (71337/500000)⟩, ⟨17, true, (50339/500000)⟩, ⟨26, true, (128513/1000000)⟩, ⟨146, true, (98479/500000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 26, 31, 32, 34, 35, 36, 37, 38, 41, 43, 44, 53, 55, 57, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [31, 11, 73], ⟨24, true, (374707/1000000)⟩⟩, ⟨.polynomial 83, [81, 11, 66], ⟨39, true, (382811/1000000)⟩⟩, ⟨.polynomial 35, [10, 81, 65], ⟨45, true, (294797/1000000)⟩⟩, ⟨.polynomial 36, [11, 4, 62], ⟨49, true, (163493/500000)⟩⟩, ⟨.polynomial 84, [80, 17, 69], ⟨239, true, (68383/200000)⟩⟩, ⟨.polynomial 85, [76, 14, 8], ⟨258, true, (198087/500000)⟩⟩, ⟨.polynomial 90, [13, 72, 38], ⟨134, true, (5457/12500)⟩⟩, ⟨.polynomial 40, [23, 7, 62], ⟨359, true, (365371/1000000)⟩⟩]
def state35 : List Endpoint := [⟨359, true, (365371/1000000)⟩, ⟨134, true, (5457/12500)⟩, ⟨258, true, (198087/500000)⟩, ⟨239, true, (68383/200000)⟩, ⟨49, true, (163493/500000)⟩, ⟨45, true, (294797/1000000)⟩, ⟨39, true, (382811/1000000)⟩, ⟨24, true, (374707/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [74, 41, 12], ⟨138, true, (328309/1000000)⟩⟩, ⟨.polynomial 44, [27, 68, 63], ⟨489, true, (326399/1000000)⟩⟩, ⟨.polynomial 91, [32, 63], ⟨47, true, (109787/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (7043/12500)⟩⟩, ⟨.polynomial 50, [27], ⟨135, false, (874449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 86, 24, 44, 38, 88, 81], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 23, 91, 45, 11, 37, 76], ⟨456, true, (171551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 24, 92, 46, 29, 89, 32], ⟨146, true, (197769/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (197769/1000000)⟩, ⟨456, true, (171551/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨145, false, (7043/12500)⟩, ⟨47, true, (109787/1000000)⟩, ⟨489, true, (326399/1000000)⟩, ⟨138, true, (328309/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 25, 93, 47, 5, 38, 34], ⟨467, true, (3841/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 26, 94, 48, 13, 89, 7], ⟨469, true, (193127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 27, 95, 49, 19, 30, 72], ⟨679, true, (22073/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 48, 43, 99, 97, 40, 76], ⟨169, true, (8109/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 36, 99, 47, 98, 41, 77], ⟨179, true, (24749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 7, 98, 101, 51, 47, 26], ⟨167, true, (162017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 7, 93, 95, 104, 36, 57], ⟨16, true, (1564/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [70, 82, 35, 45, 42, 13], ⟨478, true, (70647/500000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (70647/500000)⟩, ⟨16, true, (1564/15625)⟩, ⟨167, true, (162017/1000000)⟩, ⟨179, true, (24749/200000)⟩, ⟨169, true, (8109/40000)⟩, ⟨679, true, (22073/200000)⟩, ⟨469, true, (193127/500000)⟩, ⟨467, true, (3841/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 90, 31, 107, 23, 106], ⟨26, true, (16167/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 84, 25, 53, 59, 39, 103], ⟨17, true, (50371/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 46, 92, 55, 62, 14], ⟨456, false, (5021/12500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 7, 92, 93, 94, 19], ⟨356, true, (2231/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 8, 93, 94, 96, 45, 18], ⟨468, true, (70597/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 9, 94, 95, 16, 86], ⟨156, false, (313097/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 9, 89, 90, 1, 34, 32], ⟨678, true, (68919/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 87, 89, 46, 24, 38], ⟨347, true, (174867/1000000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (174867/1000000)⟩, ⟨678, true, (68919/500000)⟩, ⟨156, false, (313097/500000)⟩, ⟨468, true, (70597/500000)⟩, ⟨356, true, (2231/15625)⟩, ⟨456, false, (5021/12500)⟩, ⟨17, true, (50371/500000)⟩, ⟨26, true, (16167/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 37, 38, 90, 56, 9, 109], ⟨67, true, (147793/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 87, 88, 39, 114, 58, 31], ⟨37, true, (185883/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 88, 89, 40, 101, 25, 55], ⟨137, true, (7723/20000)⟩⟩, ⟨.polynomial 55, [115, 112, 21], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 92, [25, 115, 99], ⟨45, true, (295787/1000000)⟩⟩, ⟨.polynomial 56, [116, 4, 93], ⟨56, true, (333793/1000000)⟩⟩, ⟨.polynomial 57, [114, 109, 10], ⟨235, true, (20549/62500)⟩⟩, ⟨.polynomial 59, [112, 110, 24], ⟨245, true, (357551/1000000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (357551/1000000)⟩, ⟨235, true, (20549/62500)⟩, ⟨56, true, (333793/1000000)⟩, ⟨45, true, (295787/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (7723/20000)⟩, ⟨37, true, (185883/500000)⟩, ⟨67, true, (147793/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨245, true, (357551/1000000)⟩, ⟨235, true, (20549/62500)⟩, ⟨56, true, (333793/1000000)⟩, ⟨45, true, (295787/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (7723/20000)⟩, ⟨37, true, (185883/500000)⟩, ⟨347, true, (174867/1000000)⟩, ⟨678, true, (68919/500000)⟩, ⟨468, true, (70597/500000)⟩, ⟨356, true, (2231/15625)⟩, ⟨456, false, (5021/12500)⟩, ⟨17, true, (50371/500000)⟩, ⟨26, true, (16167/125000)⟩, ⟨478, true, (70647/500000)⟩, ⟨16, true, (1564/15625)⟩, ⟨167, true, (162017/1000000)⟩, ⟨179, true, (24749/200000)⟩, ⟨169, true, (8109/40000)⟩, ⟨679, true, (22073/200000)⟩, ⟨469, true, (193127/500000)⟩, ⟨467, true, (3841/25000)⟩, ⟨146, true, (197769/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨47, true, (109787/1000000)⟩, ⟨359, true, (365371/1000000)⟩, ⟨258, true, (198087/500000)⟩, ⟨239, true, (68383/200000)⟩, ⟨379, true, (134533/1000000)⟩, ⟨568, true, (2527/12500)⟩, ⟨168, true, (56703/500000)⟩, ⟨346, true, (73301/500000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (196811/1000000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨248, true, (147927/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 34, 35, 40, 43, 44, 47, 49, 50, 55, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [76, 72, 21], ⟨247, true, (8491/25000)⟩⟩, ⟨.polynomial 62, [73, 34, 9], ⟨278, true, (82963/250000)⟩⟩, ⟨.polynomial 88, [34, 71, 24], ⟨134, true, (437371/1000000)⟩⟩, ⟨.polynomial 93, [10, 32, 65], ⟨349, true, (503/1250)⟩⟩, ⟨.polynomial 64, [73, 27, 35], ⟨138, true, (328371/1000000)⟩⟩, ⟨.polynomial 65, [74, 73, 23], ⟨139, true, (15549/40000)⟩⟩, ⟨.polynomial 66, [69, 68, 23], ⟨149, true, (61949/200000)⟩⟩, ⟨.polynomial 67, [21, 69, 64], ⟨489, true, (163647/500000)⟩⟩]
def state40 : List Endpoint := [⟨489, true, (163647/500000)⟩, ⟨149, true, (61949/200000)⟩, ⟨139, true, (15549/40000)⟩, ⟨138, true, (328371/1000000)⟩, ⟨349, true, (503/1250)⟩, ⟨134, true, (437371/1000000)⟩, ⟨278, true, (82963/250000)⟩, ⟨247, true, (8491/25000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [69, 67, 24], ⟨156, true, (348017/1000000)⟩⟩, ⟨.polynomial 69, [68, 67, 28], ⟨569, true, (59273/200000)⟩⟩, ⟨.polynomial 4, [88, 85, 38, 46, 58], ⟨234, true, (131341/1000000)⟩⟩, ⟨.polynomial 70, [46, 6, 82, 81, 51], ⟨358, true, (73349/500000)⟩⟩, ⟨.polynomial 94, [83, 6, 8, 7, 52], ⟨389, true, (233409/1000000)⟩⟩, ⟨.polynomial 71, [2, 78, 13, 84, 52], ⟨248, true, (18573/125000)⟩⟩, ⟨.polynomial 72, [13, 6, 0, 76, 64], ⟨478, true, (142591/1000000)⟩⟩, ⟨.polynomial 73, [12, 80, 86, 82, 54], ⟨148, true, (5443/25000)⟩⟩]
def state41 : List Endpoint := [⟨148, true, (5443/25000)⟩, ⟨478, true, (142591/1000000)⟩, ⟨248, true, (18573/125000)⟩, ⟨389, true, (233409/1000000)⟩, ⟨358, true, (73349/500000)⟩, ⟨234, true, (131341/1000000)⟩, ⟨569, true, (59273/200000)⟩, ⟨156, true, (348017/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 11, [100, 89, 98, 17, 71], ⟨357, true, (137853/1000000)⟩⟩, ⟨.polynomial 74, [87, 82, 5, 84, 59], ⟨345, true, (6283/50000)⟩⟩, ⟨.polynomial 13, [103, 11, 99, 95, 67], ⟨14, true, (130767/1000000)⟩⟩, ⟨.polynomial 75, [95, 9, 93, 39, 30], ⟨269, true, (31609/200000)⟩⟩, ⟨.polynomial 16, [19, 77, 18, 82, 64], ⟨279, true, (82993/500000)⟩⟩, ⟨.polynomial 21, [7, 55, 13, 34, 96, 101, 69], ⟨46, true, (31059/200000)⟩⟩, ⟨.polynomial 76, [82, 105, 16, 24, 48, 37, 46], ⟨69, true, (200097/1000000)⟩⟩, ⟨.polynomial 77, [88, 102, 11, 99, 94, 97, 62], ⟨268, true, (50557/500000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (50557/500000)⟩, ⟨69, true, (200097/1000000)⟩, ⟨46, true, (31059/200000)⟩, ⟨279, true, (82993/500000)⟩, ⟨269, true, (31609/200000)⟩, ⟨14, true, (130767/1000000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 28, [10, 92, 16, 103, 99, 47, 72], ⟨346, true, (147063/1000000)⟩⟩, ⟨.polynomial 78, [98, 17, 23, 89, 52, 87, 75], ⟨578, true, (55987/500000)⟩⟩, ⟨.polynomial 95, [97, 43, 18, 31, 13, 89, 73], ⟨178, true, (95707/500000)⟩⟩, ⟨.polynomial 80, [97, 107, 65, 50, 64, 57, 80], ⟨168, true, (22723/200000)⟩⟩, ⟨.polynomial 81, [10, 0, 95, 51, 98, 37, 68], ⟨568, true, (202903/1000000)⟩⟩, ⟨.polynomial 89, [13, 97, 24, 49, 100, 47, 69], ⟨689, true, (230147/1000000)⟩⟩, ⟨.polynomial 31, [114, 47, 68, 59, 67, 88, 54], ⟨79, true, (126339/1000000)⟩⟩, ⟨.polynomial 32, [101, 88, 26, 89, 19, 48, 73], ⟨379, true, (134909/1000000)⟩⟩]
def state43 : List Endpoint := [⟨379, true, (134909/1000000)⟩, ⟨79, true, (126339/1000000)⟩, ⟨689, true, (230147/1000000)⟩, ⟨568, true, (202903/1000000)⟩, ⟨168, true, (22723/200000)⟩, ⟨178, true, (95707/500000)⟩, ⟨578, true, (55987/500000)⟩, ⟨346, true, (147063/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨379, true, (134909/1000000)⟩, ⟨79, true, (126339/1000000)⟩, ⟨689, true, (230147/1000000)⟩, ⟨568, true, (202903/1000000)⟩, ⟨168, true, (22723/200000)⟩, ⟨178, true, (95707/500000)⟩, ⟨578, true, (55987/500000)⟩, ⟨346, true, (147063/1000000)⟩, ⟨268, true, (50557/500000)⟩, ⟨69, true, (200097/1000000)⟩, ⟨46, true, (31059/200000)⟩, ⟨279, true, (82993/500000)⟩, ⟨269, true, (31609/200000)⟩, ⟨14, true, (130767/1000000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩, ⟨148, true, (5443/25000)⟩, ⟨478, true, (142591/1000000)⟩, ⟨248, true, (18573/125000)⟩, ⟨156, true, (348017/1000000)⟩, ⟨139, true, (15549/40000)⟩, ⟨247, true, (8491/25000)⟩, ⟨245, true, (357551/1000000)⟩, ⟨56, true, (333793/1000000)⟩, ⟨45, true, (295787/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (7723/20000)⟩, ⟨37, true, (185883/500000)⟩, ⟨347, true, (174867/1000000)⟩, ⟨356, true, (2231/15625)⟩, ⟨17, true, (50371/500000)⟩, ⟨26, true, (16167/125000)⟩, ⟨146, true, (197769/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨47, true, (109787/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 31, 32, 34, 35, 36, 37, 38, 39, 42, 44, 45, 54, 55, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [31, 10, 74], ⟨24, true, (377631/1000000)⟩⟩, ⟨.polynomial 83, [82, 10, 67], ⟨39, true, (386097/1000000)⟩⟩, ⟨.polynomial 36, [36, 3, 62], ⟨49, true, (164563/500000)⟩⟩, ⟨.polynomial 84, [80, 15, 69], ⟨239, true, (68809/200000)⟩⟩, ⟨.polynomial 85, [76, 12, 7], ⟨258, true, (397017/1000000)⟩⟩, ⟨.polynomial 90, [12, 72, 37], ⟨134, true, (54729/125000)⟩⟩, ⟨.polynomial 40, [21, 6, 62], ⟨359, true, (182881/500000)⟩⟩, ⟨.polynomial 42, [74, 40, 11], ⟨138, true, (16429/50000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (16429/50000)⟩, ⟨359, true, (182881/500000)⟩, ⟨134, true, (54729/125000)⟩, ⟨258, true, (397017/1000000)⟩, ⟨239, true, (68809/200000)⟩, ⟨49, true, (164563/500000)⟩, ⟨39, true, (386097/1000000)⟩, ⟨24, true, (377631/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 44, [25, 68, 63], ⟨489, true, (328591/1000000)⟩⟩, ⟨.polynomial 91, [30, 63], ⟨47, true, (110557/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (70271/125000)⟩⟩, ⟨.polynomial 50, [25], ⟨135, false, (43717/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 86, 22, 43, 37, 88, 81], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 21, 91, 44, 37, 35, 76], ⟨456, true, (537/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 22, 92, 45, 27, 89, 30], ⟨146, true, (39631/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 23, 93, 46, 5, 36, 32], ⟨467, true, (31007/200000)⟩⟩]
def state45 : List Endpoint := [⟨467, true, (31007/200000)⟩, ⟨146, true, (39631/200000)⟩, ⟨456, true, (537/3125)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨145, false, (70271/125000)⟩, ⟨47, true, (110557/1000000)⟩, ⟨489, true, (328591/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 24, 94, 47, 13, 89, 7], ⟨469, true, (388081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 25, 95, 48, 18, 28, 72], ⟨679, true, (22151/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 47, 41, 99, 97, 38, 76], ⟨169, true, (10281/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 34, 99, 46, 98, 39, 77], ⟨179, true, (124377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 7, 98, 101, 50, 46, 25], ⟨167, true, (81459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 7, 93, 95, 104, 34, 57], ⟨16, true, (50063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [70, 82, 33, 43, 40, 13], ⟨478, true, (143093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 90, 30, 107, 22, 106], ⟨26, true, (129713/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (129713/1000000)⟩, ⟨478, true, (143093/1000000)⟩, ⟨16, true, (50063/500000)⟩, ⟨167, true, (81459/500000)⟩, ⟨179, true, (124377/1000000)⟩, ⟨169, true, (10281/50000)⟩, ⟨679, true, (22151/200000)⟩, ⟨469, true, (388081/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 84, 24, 52, 59, 37, 103], ⟨17, true, (25199/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 44, 92, 54, 62, 14], ⟨456, false, (400409/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 7, 92, 93, 94, 19], ⟨356, true, (142837/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 8, 93, 94, 96, 43, 18], ⟨468, true, (141563/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 9, 94, 95, 16, 86], ⟨156, false, (313057/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 9, 89, 90, 1, 33, 31], ⟨678, true, (69241/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 87, 89, 44, 24, 37], ⟨347, true, (175207/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 36, 37, 90, 54, 9, 109], ⟨67, true, (2326/15625)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (2326/15625)⟩, ⟨347, true, (175207/1000000)⟩, ⟨678, true, (69241/500000)⟩, ⟨156, false, (313057/500000)⟩, ⟨468, true, (141563/1000000)⟩, ⟨356, true, (142837/1000000)⟩, ⟨456, false, (400409/1000000)⟩, ⟨17, true, (25199/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 87, 88, 38, 114, 57, 30], ⟨37, true, (14897/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 88, 89, 39, 101, 25, 53], ⟨137, true, (77473/200000)⟩⟩, ⟨.polynomial 55, [115, 112, 21], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 92, [25, 115, 99], ⟨45, true, (296557/1000000)⟩⟩, ⟨.polynomial 56, [116, 4, 93], ⟨56, true, (20929/62500)⟩⟩, ⟨.polynomial 57, [114, 109, 10], ⟨235, true, (328837/1000000)⟩⟩, ⟨.polynomial 59, [112, 110, 24], ⟨245, true, (4473/12500)⟩⟩, ⟨.polynomial 60, [113, 109, 23], ⟨247, true, (68207/200000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (68207/200000)⟩, ⟨245, true, (4473/12500)⟩, ⟨235, true, (328837/1000000)⟩, ⟨56, true, (20929/62500)⟩, ⟨45, true, (296557/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (77473/200000)⟩, ⟨37, true, (14897/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨247, true, (68207/200000)⟩, ⟨245, true, (4473/12500)⟩, ⟨235, true, (328837/1000000)⟩, ⟨56, true, (20929/62500)⟩, ⟨45, true, (296557/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (77473/200000)⟩, ⟨37, true, (14897/40000)⟩, ⟨347, true, (175207/1000000)⟩, ⟨678, true, (69241/500000)⟩, ⟨468, true, (141563/1000000)⟩, ⟨356, true, (142837/1000000)⟩, ⟨456, false, (400409/1000000)⟩, ⟨17, true, (25199/250000)⟩, ⟨26, true, (129713/1000000)⟩, ⟨478, true, (143093/1000000)⟩, ⟨16, true, (50063/500000)⟩, ⟨167, true, (81459/500000)⟩, ⟨179, true, (124377/1000000)⟩, ⟨169, true, (10281/50000)⟩, ⟨679, true, (22151/200000)⟩, ⟨469, true, (388081/1000000)⟩, ⟨146, true, (39631/200000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨47, true, (110557/1000000)⟩, ⟨359, true, (182881/500000)⟩, ⟨258, true, (397017/1000000)⟩, ⟨239, true, (68809/200000)⟩, ⟨379, true, (134909/1000000)⟩, ⟨568, true, (202903/1000000)⟩, ⟨168, true, (22723/200000)⟩, ⟨346, true, (147063/1000000)⟩, ⟨268, true, (50557/500000)⟩, ⟨69, true, (200097/1000000)⟩, ⟨345, true, (6283/50000)⟩, ⟨248, true, (18573/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 33, 35, 36, 40, 43, 44, 47, 48, 49, 54, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [72, 33, 9], ⟨278, true, (83149/250000)⟩⟩, ⟨.polynomial 88, [33, 70, 23], ⟨134, true, (219109/500000)⟩⟩, ⟨.polynomial 93, [10, 31, 64], ⟨349, true, (100779/250000)⟩⟩, ⟨.polynomial 64, [72, 26, 34], ⟨138, true, (82147/250000)⟩⟩, ⟨.polynomial 65, [73, 72, 23], ⟨139, true, (19581/50000)⟩⟩, ⟨.polynomial 66, [68, 67, 23], ⟨149, true, (310377/1000000)⟩⟩, ⟨.polynomial 67, [21, 68, 63], ⟨489, true, (329093/1000000)⟩⟩, ⟨.polynomial 68, [68, 66, 24], ⟨156, true, (174459/500000)⟩⟩]
def state49 : List Endpoint := [⟨156, true, (174459/500000)⟩, ⟨489, true, (329093/1000000)⟩, ⟨149, true, (310377/1000000)⟩, ⟨139, true, (19581/50000)⟩, ⟨138, true, (82147/250000)⟩, ⟨349, true, (100779/250000)⟩, ⟨134, true, (219109/500000)⟩, ⟨278, true, (83149/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [67, 66, 28], ⟨569, true, (59351/200000)⟩⟩, ⟨.polynomial 4, [87, 84, 37, 45, 57], ⟨234, true, (131959/1000000)⟩⟩, ⟨.polynomial 70, [45, 6, 81, 80, 50], ⟨358, true, (29357/200000)⟩⟩, ⟨.polynomial 94, [82, 6, 8, 7, 51], ⟨389, true, (234229/1000000)⟩⟩, ⟨.polynomial 71, [2, 77, 13, 83, 51], ⟨248, true, (7443/50000)⟩⟩, ⟨.polynomial 72, [13, 6, 0, 75, 63], ⟨478, true, (143841/1000000)⟩⟩, ⟨.polynomial 73, [12, 79, 85, 81, 53], ⟨148, true, (108989/500000)⟩⟩, ⟨.polynomial 11, [99, 88, 97, 17, 70], ⟨357, true, (6893/50000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (6893/50000)⟩, ⟨148, true, (108989/500000)⟩, ⟨478, true, (143841/1000000)⟩, ⟨248, true, (7443/50000)⟩, ⟨389, true, (234229/1000000)⟩, ⟨358, true, (29357/200000)⟩, ⟨234, true, (131959/1000000)⟩, ⟨569, true, (59351/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [86, 81, 5, 83, 58], ⟨345, true, (125689/1000000)⟩⟩, ⟨.polynomial 13, [102, 11, 98, 94, 66], ⟨14, true, (409/3125)⟩⟩, ⟨.polynomial 75, [94, 9, 92, 39, 30], ⟨269, true, (159061/1000000)⟩⟩, ⟨.polynomial 16, [19, 76, 18, 81, 63], ⟨279, true, (83257/500000)⟩⟩, ⟨.polynomial 21, [7, 54, 13, 34, 95, 100, 68], ⟨46, true, (78161/500000)⟩⟩, ⟨.polynomial 76, [81, 104, 16, 24, 47, 37, 45], ⟨69, true, (50441/250000)⟩⟩, ⟨.polynomial 77, [87, 101, 11, 98, 93, 96, 61], ⟨268, true, (5057/50000)⟩⟩, ⟨.polynomial 28, [10, 91, 16, 102, 98, 46, 71], ⟨346, true, (14729/100000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (14729/100000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (50441/250000)⟩, ⟨46, true, (78161/500000)⟩, ⟨279, true, (83257/500000)⟩, ⟨269, true, (159061/1000000)⟩, ⟨14, true, (409/3125)⟩, ⟨345, true, (125689/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 78, [97, 17, 23, 88, 51, 86, 74], ⟨578, true, (112333/1000000)⟩⟩, ⟨.polynomial 95, [96, 43, 18, 31, 13, 88, 72], ⟨178, true, (192889/1000000)⟩⟩, ⟨.polynomial 80, [96, 106, 64, 49, 63, 56, 79], ⟨168, true, (113707/1000000)⟩⟩, ⟨.polynomial 81, [10, 0, 94, 50, 97, 37, 67], ⟨568, true, (101641/500000)⟩⟩, ⟨.polynomial 89, [13, 96, 24, 49, 99, 47, 68], ⟨689, true, (115751/500000)⟩⟩, ⟨.polynomial 31, [113, 47, 67, 58, 66, 87, 53], ⟨79, true, (126903/1000000)⟩⟩, ⟨.polynomial 32, [100, 87, 26, 88, 19, 48, 72], ⟨379, true, (135057/1000000)⟩⟩, ⟨.polynomial 33, [45, 10, 107], ⟨24, true, (75807/200000)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (75807/200000)⟩, ⟨379, true, (135057/1000000)⟩, ⟨79, true, (126903/1000000)⟩, ⟨689, true, (115751/500000)⟩, ⟨568, true, (101641/500000)⟩, ⟨168, true, (113707/1000000)⟩, ⟨178, true, (192889/1000000)⟩, ⟨578, true, (112333/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨24, true, (75807/200000)⟩, ⟨379, true, (135057/1000000)⟩, ⟨79, true, (126903/1000000)⟩, ⟨689, true, (115751/500000)⟩, ⟨568, true, (101641/500000)⟩, ⟨168, true, (113707/1000000)⟩, ⟨178, true, (192889/1000000)⟩, ⟨578, true, (112333/1000000)⟩, ⟨346, true, (14729/100000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (50441/250000)⟩, ⟨46, true, (78161/500000)⟩, ⟨279, true, (83257/500000)⟩, ⟨269, true, (159061/1000000)⟩, ⟨14, true, (409/3125)⟩, ⟨345, true, (125689/1000000)⟩, ⟨357, true, (6893/50000)⟩, ⟨148, true, (108989/500000)⟩, ⟨478, true, (143841/1000000)⟩, ⟨248, true, (7443/50000)⟩, ⟨156, true, (174459/500000)⟩, ⟨139, true, (19581/50000)⟩, ⟨247, true, (68207/200000)⟩, ⟨245, true, (4473/12500)⟩, ⟨56, true, (20929/62500)⟩, ⟨45, true, (296557/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (77473/200000)⟩, ⟨37, true, (14897/40000)⟩, ⟨347, true, (175207/1000000)⟩, ⟨356, true, (142837/1000000)⟩, ⟨17, true, (25199/250000)⟩, ⟨26, true, (129713/1000000)⟩, ⟨146, true, (39631/200000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨47, true, (110557/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 32, 33, 35, 36, 37, 38, 39, 40, 43, 45, 46, 54, 55, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [82, 10, 67], ⟨39, true, (96941/250000)⟩⟩, ⟨.polynomial 36, [36, 3, 62], ⟨49, true, (16523/50000)⟩⟩, ⟨.polynomial 84, [80, 15, 69], ⟨239, true, (345061/1000000)⟩⟩, ⟨.polynomial 85, [76, 12, 7], ⟨258, true, (198711/500000)⟩⟩, ⟨.polynomial 90, [12, 72, 37], ⟨134, true, (87689/200000)⟩⟩, ⟨.polynomial 40, [21, 6, 62], ⟨359, true, (365917/1000000)⟩⟩, ⟨.polynomial 42, [74, 40, 11], ⟨138, true, (8217/25000)⟩⟩, ⟨.polynomial 44, [25, 68, 63], ⟨489, true, (329841/1000000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (329841/1000000)⟩, ⟨138, true, (8217/25000)⟩, ⟨359, true, (365917/1000000)⟩, ⟨134, true, (87689/200000)⟩, ⟨258, true, (198711/500000)⟩, ⟨239, true, (345061/1000000)⟩, ⟨49, true, (16523/50000)⟩, ⟨39, true, (96941/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [30, 63], ⟨47, true, (111011/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (112311/200000)⟩⟩, ⟨.polynomial 50, [25], ⟨135, false, (874311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 86, 22, 43, 37, 88, 81], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 21, 91, 44, 37, 35, 76], ⟨456, true, (2688/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 22, 92, 45, 27, 89, 30], ⟨146, true, (198339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 23, 93, 46, 5, 36, 32], ⟨467, true, (155843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 24, 94, 47, 13, 89, 7], ⟨469, true, (389143/1000000)⟩⟩]
def state54 : List Endpoint := [⟨469, true, (389143/1000000)⟩, ⟨467, true, (155843/1000000)⟩, ⟨146, true, (198339/1000000)⟩, ⟨456, true, (2688/15625)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874311/1000000)⟩, ⟨145, false, (112311/200000)⟩, ⟨47, true, (111011/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 25, 95, 48, 18, 28, 72], ⟨679, true, (55471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 47, 41, 99, 97, 38, 76], ⟨169, true, (207087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 34, 99, 46, 98, 39, 77], ⟨179, true, (31171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 7, 98, 101, 50, 46, 25], ⟨167, true, (163399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 7, 93, 95, 104, 34, 57], ⟨16, true, (50071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [70, 82, 33, 43, 40, 13], ⟨478, true, (36033/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 90, 30, 107, 22, 106], ⟨26, true, (64947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 84, 24, 52, 59, 37, 103], ⟨17, true, (100821/1000000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (100821/1000000)⟩, ⟨26, true, (64947/500000)⟩, ⟨478, true, (36033/250000)⟩, ⟨16, true, (50071/500000)⟩, ⟨167, true, (163399/1000000)⟩, ⟨179, true, (31171/250000)⟩, ⟨169, true, (207087/1000000)⟩, ⟨679, true, (55471/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 44, 92, 54, 62, 14], ⟨456, false, (399837/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 7, 92, 93, 94, 19], ⟨356, true, (71429/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 8, 93, 94, 96, 43, 18], ⟨468, true, (70883/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 9, 94, 95, 16, 86], ⟨156, false, (626093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 9, 89, 90, 1, 33, 31], ⟨678, true, (69409/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 87, 89, 44, 24, 37], ⟨347, true, (87677/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 36, 37, 90, 54, 9, 109], ⟨67, true, (149539/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 87, 88, 38, 114, 57, 30], ⟨37, true, (186371/500000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (186371/500000)⟩, ⟨67, true, (149539/1000000)⟩, ⟨347, true, (87677/500000)⟩, ⟨678, true, (69409/500000)⟩, ⟨156, false, (626093/1000000)⟩, ⟨468, true, (70883/500000)⟩, ⟨356, true, (71429/500000)⟩, ⟨456, false, (399837/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨37, true, (186371/500000)⟩, ⟨67, true, (149539/1000000)⟩, ⟨347, true, (87677/500000)⟩, ⟨678, true, (69409/500000)⟩, ⟨468, true, (70883/500000)⟩, ⟨356, true, (71429/500000)⟩, ⟨456, false, (399837/1000000)⟩, ⟨17, true, (100821/1000000)⟩, ⟨26, true, (64947/500000)⟩, ⟨478, true, (36033/250000)⟩, ⟨16, true, (50071/500000)⟩, ⟨167, true, (163399/1000000)⟩, ⟨179, true, (31171/250000)⟩, ⟨169, true, (207087/1000000)⟩, ⟨679, true, (55471/500000)⟩, ⟨469, true, (389143/1000000)⟩, ⟨467, true, (155843/1000000)⟩, ⟨146, true, (198339/1000000)⟩, ⟨456, true, (2688/15625)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874311/1000000)⟩, ⟨47, true, (111011/1000000)⟩, ⟨138, true, (8217/25000)⟩, ⟨359, true, (365917/1000000)⟩, ⟨258, true, (198711/500000)⟩, ⟨239, true, (345061/1000000)⟩, ⟨379, true, (135057/1000000)⟩, ⟨568, true, (101641/500000)⟩, ⟨168, true, (113707/1000000)⟩, ⟨578, true, (112333/1000000)⟩, ⟨346, true, (14729/100000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (50441/250000)⟩, ⟨345, true, (125689/1000000)⟩, ⟨248, true, (7443/50000)⟩, ⟨139, true, (19581/50000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 33, 36, 37, 39, 40, 41, 42, 47, 51, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [40, 56, 57, 29, 69, 22, 35], ⟨137, true, (12123/31250)⟩⟩, ⟨.polynomial 55, [83, 80, 20], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 92, [23, 83, 67], ⟨45, true, (297011/1000000)⟩⟩, ⟨.polynomial 56, [84, 4, 61], ⟨56, true, (335539/1000000)⟩⟩, ⟨.polynomial 57, [82, 77, 9], ⟨235, true, (164429/500000)⟩⟩, ⟨.polynomial 59, [80, 78, 23], ⟨245, true, (22377/62500)⟩⟩, ⟨.polynomial 60, [81, 77, 22], ⟨247, true, (341843/1000000)⟩⟩, ⟨.polynomial 62, [78, 38, 10], ⟨278, true, (166479/500000)⟩⟩]
def state57 : List Endpoint := [⟨278, true, (166479/500000)⟩, ⟨247, true, (341843/1000000)⟩, ⟨245, true, (22377/62500)⟩, ⟨235, true, (164429/500000)⟩, ⟨56, true, (335539/1000000)⟩, ⟨45, true, (297011/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (12123/31250)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 88, [38, 76, 25], ⟨134, true, (438629/1000000)⟩⟩, ⟨.polynomial 93, [11, 35, 70], ⟨349, true, (403411/1000000)⟩⟩, ⟨.polynomial 64, [78, 29, 38], ⟨138, true, (328681/1000000)⟩⟩, ⟨.polynomial 65, [79, 78, 24], ⟨139, true, (393087/1000000)⟩⟩, ⟨.polynomial 66, [74, 73, 24], ⟨149, true, (77671/250000)⟩⟩, ⟨.polynomial 67, [22, 74, 69], ⟨489, true, (82533/250000)⟩⟩, ⟨.polynomial 68, [74, 72, 25], ⟨156, true, (349399/1000000)⟩⟩, ⟨.polynomial 69, [73, 72, 29], ⟨569, true, (148471/500000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (148471/500000)⟩, ⟨156, true, (349399/1000000)⟩, ⟨489, true, (82533/250000)⟩, ⟨149, true, (77671/250000)⟩, ⟨139, true, (393087/1000000)⟩, ⟨138, true, (328681/1000000)⟩, ⟨349, true, (403411/1000000)⟩, ⟨134, true, (438629/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [93, 90, 41, 50, 63], ⟨234, true, (1653/12500)⟩⟩, ⟨.polynomial 70, [50, 6, 87, 86, 56], ⟨358, true, (73407/500000)⟩⟩, ⟨.polynomial 94, [88, 6, 8, 7, 57], ⟨389, true, (46921/200000)⟩⟩, ⟨.polynomial 71, [2, 83, 13, 89, 57], ⟨248, true, (37251/250000)⟩⟩, ⟨.polynomial 72, [13, 6, 0, 81, 69], ⟨478, true, (28913/200000)⟩⟩, ⟨.polynomial 73, [12, 85, 91, 87, 59], ⟨148, true, (109051/500000)⟩⟩, ⟨.polynomial 11, [105, 94, 103, 17, 76], ⟨357, true, (137863/1000000)⟩⟩, ⟨.polynomial 74, [92, 87, 5, 89, 64], ⟨345, true, (125699/1000000)⟩⟩]
def state59 : List Endpoint := [⟨345, true, (125699/1000000)⟩, ⟨357, true, (137863/1000000)⟩, ⟨148, true, (109051/500000)⟩, ⟨478, true, (28913/200000)⟩, ⟨248, true, (37251/250000)⟩, ⟨389, true, (46921/200000)⟩, ⟨358, true, (73407/500000)⟩, ⟨234, true, (1653/12500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 13, [108, 11, 104, 100, 72], ⟨14, true, (65467/500000)⟩⟩, ⟨.polynomial 75, [100, 9, 98, 40, 31], ⟨269, true, (159579/1000000)⟩⟩, ⟨.polynomial 16, [19, 82, 18, 87, 69], ⟨279, true, (166803/1000000)⟩⟩, ⟨.polynomial 21, [7, 59, 13, 35, 101, 106, 74], ⟨46, true, (156861/1000000)⟩⟩, ⟨.polynomial 76, [87, 110, 16, 24, 51, 38, 48], ⟨69, true, (10133/50000)⟩⟩, ⟨.polynomial 77, [93, 107, 11, 104, 99, 102, 67], ⟨268, true, (101149/1000000)⟩⟩, ⟨.polynomial 28, [10, 97, 16, 108, 104, 49, 77], ⟨346, true, (18427/125000)⟩⟩, ⟨.polynomial 78, [103, 17, 23, 94, 55, 92, 80], ⟨578, true, (4501/40000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (4501/40000)⟩, ⟨346, true, (18427/125000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (10133/50000)⟩, ⟨46, true, (156861/1000000)⟩, ⟨279, true, (166803/1000000)⟩, ⟨269, true, (159579/1000000)⟩, ⟨14, true, (65467/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [102, 44, 18, 31, 13, 94, 78], ⟨178, true, (96837/500000)⟩⟩, ⟨.polynomial 80, [102, 112, 70, 52, 69, 60, 85], ⟨168, true, (56877/500000)⟩⟩, ⟨.polynomial 81, [10, 0, 100, 53, 103, 38, 73], ⟨568, true, (6359/31250)⟩⟩, ⟨.polynomial 89, [13, 102, 24, 50, 105, 48, 74], ⟨689, true, (116121/500000)⟩⟩, ⟨.polynomial 31, [119, 48, 73, 62, 72, 93, 56], ⟨79, true, (127169/1000000)⟩⟩, ⟨.polynomial 32, [106, 93, 26, 94, 19, 49, 78], ⟨379, true, (1081/8000)⟩⟩, ⟨.polynomial 33, [46, 10, 113], ⟨24, true, (75951/200000)⟩⟩, ⟨.polynomial 83, [121, 10, 106], ⟨39, true, (19433/50000)⟩⟩]
def state61 : List Endpoint := [⟨39, true, (19433/50000)⟩, ⟨24, true, (75951/200000)⟩, ⟨379, true, (1081/8000)⟩, ⟨79, true, (127169/1000000)⟩, ⟨689, true, (116121/500000)⟩, ⟨568, true, (6359/31250)⟩, ⟨168, true, (56877/500000)⟩, ⟨178, true, (96837/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨39, true, (19433/50000)⟩, ⟨24, true, (75951/200000)⟩, ⟨379, true, (1081/8000)⟩, ⟨79, true, (127169/1000000)⟩, ⟨689, true, (116121/500000)⟩, ⟨568, true, (6359/31250)⟩, ⟨168, true, (56877/500000)⟩, ⟨178, true, (96837/500000)⟩, ⟨578, true, (4501/40000)⟩, ⟨346, true, (18427/125000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (10133/50000)⟩, ⟨279, true, (166803/1000000)⟩, ⟨269, true, (159579/1000000)⟩, ⟨14, true, (65467/500000)⟩, ⟨345, true, (125699/1000000)⟩, ⟨357, true, (137863/1000000)⟩, ⟨148, true, (109051/500000)⟩, ⟨478, true, (28913/200000)⟩, ⟨248, true, (37251/250000)⟩, ⟨156, true, (349399/1000000)⟩, ⟨139, true, (393087/1000000)⟩, ⟨247, true, (341843/1000000)⟩, ⟨245, true, (22377/62500)⟩, ⟨56, true, (335539/1000000)⟩, ⟨45, true, (297011/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (12123/31250)⟩, ⟨37, true, (186371/500000)⟩, ⟨347, true, (87677/500000)⟩, ⟨356, true, (71429/500000)⟩, ⟨17, true, (100821/1000000)⟩, ⟨26, true, (64947/500000)⟩, ⟨146, true, (198339/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨47, true, (111011/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 25, 28, 33, 34, 36, 37, 38, 39, 40, 42, 45, 47, 48, 57, 59, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 36, [35, 3, 61], ⟨49, true, (16559/50000)⟩⟩, ⟨.polynomial 84, [79, 14, 68], ⟨239, true, (345579/1000000)⟩⟩, ⟨.polynomial 85, [75, 12, 7], ⟨258, true, (397637/1000000)⟩⟩, ⟨.polynomial 90, [12, 71, 36], ⟨134, true, (87751/200000)⟩⟩, ⟨.polynomial 40, [20, 6, 61], ⟨359, true, (91497/250000)⟩⟩, ⟨.polynomial 42, [73, 39, 11], ⟨138, true, (41091/125000)⟩⟩, ⟨.polynomial 44, [24, 67, 62], ⟨489, true, (66113/200000)⟩⟩, ⟨.polynomial 91, [29, 62], ⟨47, true, (55637/500000)⟩⟩]
def state62 : List Endpoint := [⟨47, true, (55637/500000)⟩, ⟨489, true, (66113/200000)⟩, ⟨138, true, (41091/125000)⟩, ⟨359, true, (91497/250000)⟩, ⟨134, true, (87751/200000)⟩, ⟨258, true, (397637/1000000)⟩, ⟨239, true, (345579/1000000)⟩, ⟨49, true, (16559/50000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [4], ⟨145, false, (112249/200000)⟩⟩, ⟨.polynomial 50, [24], ⟨135, false, (874301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 20, 89, 42, 35, 33, 74], ⟨456, true, (86073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 21, 90, 43, 25, 87, 28], ⟨146, true, (49607/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 22, 91, 44, 4, 34, 30], ⟨467, true, (15631/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [66, 23, 92, 45, 12, 87, 6], ⟨469, true, (97437/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 24, 93, 46, 17, 26, 70], ⟨679, true, (111037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 45, 39, 97, 95, 36, 74], ⟨169, true, (207879/1000000)⟩⟩]
def state63 : List Endpoint := [⟨169, true, (207879/1000000)⟩, ⟨679, true, (111037/1000000)⟩, ⟨469, true, (97437/250000)⟩, ⟨467, true, (15631/100000)⟩, ⟨146, true, (49607/250000)⟩, ⟨456, true, (86073/500000)⟩, ⟨135, false, (874301/1000000)⟩, ⟨145, false, (112249/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 32, 97, 44, 96, 37, 75], ⟨179, true, (3121/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 51, 96, 99, 48, 44, 24], ⟨167, true, (4091/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 7, 91, 93, 102, 32, 55], ⟨16, true, (100149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [68, 80, 31, 41, 38, 12], ⟨478, true, (72367/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 8, 88, 29, 105, 21, 104], ⟨26, true, (129987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 82, 23, 50, 57, 35, 101], ⟨17, true, (3151/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 42, 90, 52, 60, 13], ⟨456, false, (399541/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 7, 90, 91, 92, 18], ⟨356, true, (142867/1000000)⟩⟩]
def state64 : List Endpoint := [⟨356, true, (142867/1000000)⟩, ⟨456, false, (399541/1000000)⟩, ⟨17, true, (3151/31250)⟩, ⟨26, true, (129987/1000000)⟩, ⟨478, true, (72367/500000)⟩, ⟨16, true, (100149/1000000)⟩, ⟨167, true, (4091/25000)⟩, ⟨179, true, (3121/25000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 8, 91, 92, 94, 41, 17], ⟨468, true, (141881/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [70, 9, 92, 93, 15, 84], ⟨156, false, (313043/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 9, 87, 88, 1, 32, 30], ⟨678, true, (138999/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 85, 87, 42, 23, 36], ⟨347, true, (87713/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 35, 36, 88, 52, 9, 107], ⟨67, true, (149923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [69, 85, 86, 37, 112, 55, 29], ⟨37, true, (37291/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 86, 87, 38, 99, 24, 51], ⟨137, true, (15529/40000)⟩⟩, ⟨.polynomial 92, [23, 112, 96], ⟨45, true, (148637/500000)⟩⟩]
def state65 : List Endpoint := [⟨45, true, (148637/500000)⟩, ⟨137, true, (15529/40000)⟩, ⟨37, true, (37291/100000)⟩, ⟨67, true, (149923/1000000)⟩, ⟨347, true, (87713/500000)⟩, ⟨678, true, (138999/1000000)⟩, ⟨156, false, (313043/500000)⟩, ⟨468, true, (141881/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨45, true, (148637/500000)⟩, ⟨137, true, (15529/40000)⟩, ⟨37, true, (37291/100000)⟩, ⟨67, true, (149923/1000000)⟩, ⟨347, true, (87713/500000)⟩, ⟨678, true, (138999/1000000)⟩, ⟨468, true, (141881/1000000)⟩, ⟨356, true, (142867/1000000)⟩, ⟨456, false, (399541/1000000)⟩, ⟨17, true, (3151/31250)⟩, ⟨26, true, (129987/1000000)⟩, ⟨478, true, (72367/500000)⟩, ⟨16, true, (100149/1000000)⟩, ⟨167, true, (4091/25000)⟩, ⟨179, true, (3121/25000)⟩, ⟨169, true, (207879/1000000)⟩, ⟨679, true, (111037/1000000)⟩, ⟨469, true, (97437/250000)⟩, ⟨467, true, (15631/100000)⟩, ⟨146, true, (49607/250000)⟩, ⟨456, true, (86073/500000)⟩, ⟨135, false, (874301/1000000)⟩, ⟨47, true, (55637/500000)⟩, ⟨138, true, (41091/125000)⟩, ⟨359, true, (91497/250000)⟩, ⟨258, true, (397637/1000000)⟩, ⟨239, true, (345579/1000000)⟩, ⟨379, true, (1081/8000)⟩, ⟨568, true, (6359/31250)⟩, ⟨346, true, (18427/125000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (10133/50000)⟩, ⟨345, true, (125699/1000000)⟩, ⟨248, true, (37251/250000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 34, 37, 41, 42, 43, 47, 51, 58, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [81, 3, 58], ⟨56, true, (335923/1000000)⟩⟩, ⟨.polynomial 57, [79, 74, 8], ⟨235, true, (328867/1000000)⟩⟩, ⟨.polynomial 59, [77, 75, 22], ⟨245, true, (179073/500000)⟩⟩, ⟨.polynomial 60, [78, 74, 21], ⟨247, true, (34231/100000)⟩⟩, ⟨.polynomial 62, [75, 34, 9], ⟨278, true, (83287/250000)⟩⟩, ⟨.polynomial 88, [34, 73, 24], ⟨134, true, (109711/250000)⟩⟩, ⟨.polynomial 93, [10, 33, 67], ⟨349, true, (403551/1000000)⟩⟩, ⟨.polynomial 65, [75, 74, 22], ⟨139, true, (393879/1000000)⟩⟩]
def state66 : List Endpoint := [⟨139, true, (393879/1000000)⟩, ⟨349, true, (403551/1000000)⟩, ⟨134, true, (109711/250000)⟩, ⟨278, true, (83287/250000)⟩, ⟨247, true, (34231/100000)⟩, ⟨245, true, (179073/500000)⟩, ⟨235, true, (328867/1000000)⟩, ⟨56, true, (335923/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [70, 69, 22], ⟨149, true, (7771/25000)⟩⟩, ⟨.polynomial 67, [20, 70, 65], ⟨489, true, (165367/500000)⟩⟩, ⟨.polynomial 68, [70, 68, 23], ⟨156, true, (8741/25000)⟩⟩, ⟨.polynomial 69, [69, 68, 27], ⟨569, true, (297037/1000000)⟩⟩, ⟨.polynomial 4, [89, 86, 38, 45, 59], ⟨234, true, (4137/31250)⟩⟩, ⟨.polynomial 70, [45, 36, 83, 82, 52], ⟨358, true, (146827/1000000)⟩⟩, ⟨.polynomial 94, [84, 6, 7, 37, 53], ⟨389, true, (234797/1000000)⟩⟩, ⟨.polynomial 71, [2, 79, 12, 85, 53], ⟨248, true, (74541/500000)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (74541/500000)⟩, ⟨389, true, (234797/1000000)⟩, ⟨358, true, (146827/1000000)⟩, ⟨234, true, (4137/31250)⟩, ⟨569, true, (297037/1000000)⟩, ⟨156, true, (8741/25000)⟩, ⟨489, true, (165367/500000)⟩, ⟨149, true, (7771/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [12, 6, 0, 77, 65], ⟨478, true, (18123/125000)⟩⟩, ⟨.polynomial 73, [11, 81, 87, 83, 55], ⟨148, true, (27271/125000)⟩⟩, ⟨.polynomial 11, [101, 90, 99, 16, 72], ⟨357, true, (17233/125000)⟩⟩, ⟨.polynomial 74, [88, 83, 5, 85, 60], ⟨345, true, (125703/1000000)⟩⟩, ⟨.polynomial 13, [104, 11, 100, 96, 68], ⟨14, true, (65481/500000)⟩⟩, ⟨.polynomial 75, [96, 9, 94, 38, 29], ⟨269, true, (7993/50000)⟩⟩, ⟨.polynomial 16, [18, 78, 17, 83, 65], ⟨279, true, (83483/500000)⟩⟩, ⟨.polynomial 21, [7, 54, 13, 33, 97, 102, 70], ⟨46, true, (31431/200000)⟩⟩]
def state68 : List Endpoint := [⟨46, true, (31431/200000)⟩, ⟨279, true, (83483/500000)⟩, ⟨269, true, (7993/50000)⟩, ⟨14, true, (65481/500000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (17233/125000)⟩, ⟨148, true, (27271/125000)⟩, ⟨478, true, (18123/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [83, 106, 16, 23, 48, 36, 45], ⟨69, true, (203151/1000000)⟩⟩, ⟨.polynomial 77, [89, 103, 11, 100, 95, 98, 63], ⟨268, true, (101153/1000000)⟩⟩, ⟨.polynomial 28, [10, 93, 16, 104, 100, 61, 73], ⟨346, true, (4609/31250)⟩⟩, ⟨.polynomial 78, [99, 17, 22, 90, 52, 88, 76], ⟨578, true, (112631/1000000)⟩⟩, ⟨.polynomial 95, [98, 42, 18, 29, 13, 90, 74], ⟨178, true, (194107/1000000)⟩⟩, ⟨.polynomial 80, [98, 108, 66, 64, 65, 57, 81], ⟨168, true, (5689/50000)⟩⟩, ⟨.polynomial 81, [10, 0, 96, 65, 99, 36, 69], ⟨568, true, (50901/250000)⟩⟩, ⟨.polynomial 89, [13, 98, 54, 48, 101, 46, 70], ⟨689, true, (232653/1000000)⟩⟩]
def state69 : List Endpoint := [⟨689, true, (232653/1000000)⟩, ⟨568, true, (50901/250000)⟩, ⟨168, true, (5689/50000)⟩, ⟨178, true, (194107/1000000)⟩, ⟨578, true, (112631/1000000)⟩, ⟨346, true, (4609/31250)⟩, ⟨268, true, (101153/1000000)⟩, ⟨69, true, (203151/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 31, [115, 46, 69, 59, 68, 89, 53], ⟨79, true, (127303/1000000)⟩⟩, ⟨.polynomial 32, [102, 89, 56, 90, 19, 47, 74], ⟨379, true, (135159/1000000)⟩⟩, ⟨.polynomial 33, [44, 10, 109], ⟨24, true, (190071/500000)⟩⟩, ⟨.polynomial 83, [117, 10, 102], ⟨39, true, (389151/1000000)⟩⟩, ⟨.polynomial 36, [58, 3, 97], ⟨49, true, (331577/1000000)⟩⟩, ⟨.polynomial 84, [115, 15, 104], ⟨239, true, (17293/50000)⟩⟩, ⟨.polynomial 85, [111, 12, 7], ⟨258, true, (397757/1000000)⟩⟩, ⟨.polynomial 90, [12, 107, 58], ⟨134, true, (109729/250000)⟩⟩]
def state70 : List Endpoint := [⟨134, true, (109729/250000)⟩, ⟨258, true, (397757/1000000)⟩, ⟨239, true, (17293/50000)⟩, ⟨49, true, (331577/1000000)⟩, ⟨39, true, (389151/1000000)⟩, ⟨24, true, (190071/500000)⟩, ⟨379, true, (135159/1000000)⟩, ⟨79, true, (127303/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨134, true, (109729/250000)⟩, ⟨258, true, (397757/1000000)⟩, ⟨239, true, (17293/50000)⟩, ⟨49, true, (331577/1000000)⟩, ⟨39, true, (389151/1000000)⟩, ⟨24, true, (190071/500000)⟩, ⟨379, true, (135159/1000000)⟩, ⟨79, true, (127303/1000000)⟩, ⟨689, true, (232653/1000000)⟩, ⟨568, true, (50901/250000)⟩, ⟨168, true, (5689/50000)⟩, ⟨178, true, (194107/1000000)⟩, ⟨578, true, (112631/1000000)⟩, ⟨346, true, (4609/31250)⟩, ⟨268, true, (101153/1000000)⟩, ⟨279, true, (83483/500000)⟩, ⟨14, true, (65481/500000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (17233/125000)⟩, ⟨148, true, (27271/125000)⟩, ⟨478, true, (18123/125000)⟩, ⟨248, true, (74541/500000)⟩, ⟨156, true, (8741/25000)⟩, ⟨139, true, (393879/1000000)⟩, ⟨247, true, (34231/100000)⟩, ⟨245, true, (179073/500000)⟩, ⟨56, true, (335923/1000000)⟩, ⟨45, true, (148637/500000)⟩, ⟨137, true, (15529/40000)⟩, ⟨37, true, (37291/100000)⟩, ⟨347, true, (87713/500000)⟩, ⟨356, true, (142867/1000000)⟩, ⟨17, true, (3151/31250)⟩, ⟨26, true, (129987/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 29, 32, 36, 37, 39, 40, 41, 42, 44, 47, 49, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 40, [18, 6, 57], ⟨359, true, (366023/1000000)⟩⟩, ⟨.polynomial 42, [69, 36, 11], ⟨138, true, (164377/500000)⟩⟩, ⟨.polynomial 44, [22, 63, 58], ⟨489, true, (41373/125000)⟩⟩, ⟨.polynomial 91, [27, 58], ⟨47, true, (55713/500000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (140271/250000)⟩⟩, ⟨.polynomial 50, [22], ⟨135, false, (874297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 20, 85, 39, 33, 31, 70], ⟨456, true, (172213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 21, 86, 40, 23, 83, 26], ⟨146, true, (99237/500000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (99237/500000)⟩, ⟨456, true, (172213/1000000)⟩, ⟨135, false, (874297/1000000)⟩, ⟨145, false, (140271/250000)⟩, ⟨47, true, (55713/500000)⟩, ⟨489, true, (41373/125000)⟩, ⟨138, true, (164377/500000)⟩, ⟨359, true, (366023/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 22, 87, 41, 4, 32, 28], ⟨467, true, (156579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [62, 23, 88, 42, 12, 83, 6], ⟨469, true, (78019/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 24, 89, 43, 17, 25, 66], ⟨679, true, (111087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 42, 37, 93, 91, 34, 70], ⟨169, true, (104157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 30, 93, 41, 92, 35, 71], ⟨179, true, (31231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 48, 92, 95, 45, 41, 24], ⟨167, true, (81883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 7, 87, 89, 98, 30, 51], ⟨16, true, (100153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [64, 76, 30, 39, 36, 12], ⟨478, true, (72541/500000)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (72541/500000)⟩, ⟨16, true, (100153/1000000)⟩, ⟨167, true, (81883/500000)⟩, ⟨179, true, (31231/250000)⟩, ⟨169, true, (104157/500000)⟩, ⟨679, true, (111087/1000000)⟩, ⟨469, true, (78019/200000)⟩, ⟨467, true, (156579/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 8, 84, 29, 101, 21, 100], ⟨26, true, (130037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 78, 23, 47, 53, 33, 97], ⟨17, true, (100839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 40, 86, 49, 56, 13], ⟨456, false, (399391/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 7, 86, 87, 88, 18], ⟨356, true, (17859/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 8, 87, 88, 90, 39, 17], ⟨468, true, (70973/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [66, 9, 88, 89, 15, 80], ⟨156, false, (626083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 9, 83, 84, 1, 32, 30], ⟨678, true, (1391/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 9, 81, 83, 40, 23, 36], ⟨347, true, (21933/125000)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (21933/125000)⟩, ⟨678, true, (1391/10000)⟩, ⟨156, false, (626083/1000000)⟩, ⟨468, true, (70973/500000)⟩, ⟨356, true, (17859/125000)⟩, ⟨456, false, (399391/1000000)⟩, ⟨17, true, (100839/1000000)⟩, ⟨26, true, (130037/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 35, 36, 84, 50, 9, 103], ⟨67, true, (150139/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 81, 82, 37, 108, 59, 29], ⟨37, true, (186501/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 82, 83, 38, 95, 24, 49], ⟨137, true, (194191/500000)⟩⟩, ⟨.polynomial 92, [23, 108, 92], ⟨45, true, (148713/500000)⟩⟩, ⟨.polynomial 56, [109, 3, 86], ⟨56, true, (336139/1000000)⟩⟩, ⟨.polynomial 57, [107, 102, 9], ⟨235, true, (41109/125000)⟩⟩, ⟨.polynomial 59, [105, 103, 23], ⟨245, true, (358213/1000000)⟩⟩, ⟨.polynomial 60, [106, 102, 22], ⟨247, true, (342579/1000000)⟩⟩]
def state74 : List Endpoint := [⟨247, true, (342579/1000000)⟩, ⟨245, true, (358213/1000000)⟩, ⟨235, true, (41109/125000)⟩, ⟨56, true, (336139/1000000)⟩, ⟨45, true, (148713/500000)⟩, ⟨137, true, (194191/500000)⟩, ⟨37, true, (186501/500000)⟩, ⟨67, true, (150139/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨247, true, (342579/1000000)⟩, ⟨245, true, (358213/1000000)⟩, ⟨235, true, (41109/125000)⟩, ⟨56, true, (336139/1000000)⟩, ⟨45, true, (148713/500000)⟩, ⟨137, true, (194191/500000)⟩, ⟨37, true, (186501/500000)⟩, ⟨347, true, (21933/125000)⟩, ⟨678, true, (1391/10000)⟩, ⟨468, true, (70973/500000)⟩, ⟨356, true, (17859/125000)⟩, ⟨456, false, (399391/1000000)⟩, ⟨17, true, (100839/1000000)⟩, ⟨26, true, (130037/1000000)⟩, ⟨478, true, (72541/500000)⟩, ⟨167, true, (81883/500000)⟩, ⟨179, true, (31231/250000)⟩, ⟨169, true, (104157/500000)⟩, ⟨679, true, (111087/1000000)⟩, ⟨469, true, (78019/200000)⟩, ⟨146, true, (99237/500000)⟩, ⟨135, false, (874297/1000000)⟩, ⟨47, true, (55713/500000)⟩, ⟨138, true, (164377/500000)⟩, ⟨258, true, (397757/1000000)⟩, ⟨239, true, (17293/50000)⟩, ⟨379, true, (135159/1000000)⟩, ⟨568, true, (50901/250000)⟩, ⟨346, true, (4609/31250)⟩, ⟨268, true, (101153/1000000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨248, true, (74541/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (28716958931/55000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 34, 38, 41, 45, 46, 49, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [68, 29, 8], ⟨278, true, (333253/1000000)⟩⟩, ⟨.polynomial 88, [29, 66, 21], ⟨134, true, (219481/500000)⟩⟩, ⟨.polynomial 93, [9, 28, 61], ⟨349, true, (403623/1000000)⟩⟩, ⟨.polynomial 65, [68, 67, 20], ⟨139, true, (197157/500000)⟩⟩, ⟨.polynomial 66, [64, 63, 20], ⟨149, true, (77731/250000)⟩⟩, ⟨.polynomial 67, [19, 64, 59], ⟨489, true, (165541/500000)⟩⟩, ⟨.polynomial 68, [64, 62, 21], ⟨156, true, (174883/500000)⟩⟩, ⟨.polynomial 69, [63, 62, 25], ⟨569, true, (297087/1000000)⟩⟩]
def state75 : List Endpoint := [⟨569, true, (297087/1000000)⟩, ⟨156, true, (174883/500000)⟩, ⟨489, true, (165541/500000)⟩, ⟨149, true, (77731/250000)⟩, ⟨139, true, (197157/500000)⟩, ⟨349, true, (403623/1000000)⟩, ⟨134, true, (219481/500000)⟩, ⟨278, true, (333253/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 4, [82, 79, 33, 39, 53], ⟨234, true, (132463/1000000)⟩⟩, ⟨.polynomial 70, [39, 32, 76, 75, 46], ⟨358, true, (73417/500000)⟩⟩, ⟨.polynomial 94, [77, 6, 7, 33, 47], ⟨389, true, (234901/1000000)⟩⟩, ⟨.polynomial 71, [2, 73, 12, 78, 47], ⟨248, true, (149127/1000000)⟩⟩, ⟨.polynomial 72, [12, 6, 0, 71, 59], ⟨478, true, (72613/500000)⟩⟩, ⟨.polynomial 73, [11, 75, 80, 76, 49], ⟨148, true, (54551/250000)⟩⟩, ⟨.polynomial 11, [94, 83, 92, 16, 66], ⟨357, true, (27573/200000)⟩⟩, ⟨.polynomial 74, [81, 77, 5, 78, 54], ⟨345, true, (25141/200000)⟩⟩]
def state76 : List Endpoint := [⟨345, true, (25141/200000)⟩, ⟨357, true, (27573/200000)⟩, ⟨148, true, (54551/250000)⟩, ⟨478, true, (72613/500000)⟩, ⟨248, true, (149127/1000000)⟩, ⟨389, true, (234901/1000000)⟩, ⟨358, true, (73417/500000)⟩, ⟨234, true, (132463/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 13, [97, 11, 93, 89, 62], ⟨14, true, (130977/1000000)⟩⟩, ⟨.polynomial 75, [89, 9, 87, 36, 28], ⟨269, true, (160013/1000000)⟩⟩, ⟨.polynomial 16, [18, 72, 17, 77, 59], ⟨279, true, (83529/500000)⟩⟩, ⟨.polynomial 77, [81, 94, 9, 91, 86, 89, 55], ⟨268, true, (20231/200000)⟩⟩, ⟨.polynomial 28, [8, 84, 14, 95, 91, 53, 65], ⟨346, true, (14753/100000)⟩⟩, ⟨.polynomial 78, [90, 15, 20, 82, 45, 80, 68], ⟨578, true, (28173/250000)⟩⟩, ⟨.polynomial 95, [89, 38, 16, 27, 11, 82, 66], ⟨178, true, (194353/1000000)⟩⟩, ⟨.polynomial 80, [89, 99, 58, 56, 57, 50, 73], ⟨168, true, (56897/500000)⟩⟩]
def state77 : List Endpoint := [⟨168, true, (56897/500000)⟩, ⟨178, true, (194353/1000000)⟩, ⟨578, true, (28173/250000)⟩, ⟨346, true, (14753/100000)⟩, ⟨268, true, (20231/200000)⟩, ⟨279, true, (83529/500000)⟩, ⟨269, true, (160013/1000000)⟩, ⟨14, true, (130977/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 81, [8, 0, 87, 57, 90, 33, 61], ⟨568, true, (203669/1000000)⟩⟩, ⟨.polynomial 89, [11, 89, 48, 44, 92, 42, 62], ⟨689, true, (116443/500000)⟩⟩, ⟨.polynomial 31, [106, 42, 61, 52, 60, 81, 47], ⟨79, true, (63687/500000)⟩⟩, ⟨.polynomial 32, [93, 81, 50, 82, 17, 43, 66], ⟨379, true, (67589/500000)⟩⟩, ⟨.polynomial 36, [50, 1, 87], ⟨49, true, (1659/5000)⟩⟩, ⟨.polynomial 84, [104, 11, 93], ⟨239, true, (346013/1000000)⟩⟩, ⟨.polynomial 90, [9, 95, 50], ⟨134, true, (109751/250000)⟩⟩, ⟨.polynomial 40, [16, 3, 86], ⟨359, true, (366043/1000000)⟩⟩]
def state78 : List Endpoint := [⟨359, true, (366043/1000000)⟩, ⟨134, true, (109751/250000)⟩, ⟨239, true, (346013/1000000)⟩, ⟨49, true, (1659/5000)⟩, ⟨379, true, (67589/500000)⟩, ⟨79, true, (63687/500000)⟩, ⟨689, true, (116443/500000)⟩, ⟨568, true, (203669/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨359, true, (366043/1000000)⟩, ⟨134, true, (109751/250000)⟩, ⟨239, true, (346013/1000000)⟩, ⟨49, true, (1659/5000)⟩, ⟨379, true, (67589/500000)⟩, ⟨79, true, (63687/500000)⟩, ⟨689, true, (116443/500000)⟩, ⟨568, true, (203669/1000000)⟩, ⟨168, true, (56897/500000)⟩, ⟨178, true, (194353/1000000)⟩, ⟨578, true, (28173/250000)⟩, ⟨346, true, (14753/100000)⟩, ⟨268, true, (20231/200000)⟩, ⟨279, true, (83529/500000)⟩, ⟨14, true, (130977/1000000)⟩, ⟨345, true, (25141/200000)⟩, ⟨357, true, (27573/200000)⟩, ⟨148, true, (54551/250000)⟩, ⟨478, true, (72613/500000)⟩, ⟨248, true, (149127/1000000)⟩, ⟨156, true, (174883/500000)⟩, ⟨139, true, (197157/500000)⟩, ⟨247, true, (342579/1000000)⟩, ⟨245, true, (358213/1000000)⟩, ⟨56, true, (336139/1000000)⟩, ⟨45, true, (148713/500000)⟩, ⟨137, true, (194191/500000)⟩, ⟨37, true, (186501/500000)⟩, ⟨347, true, (21933/125000)⟩, ⟨356, true, (17859/125000)⟩, ⟨17, true, (100839/1000000)⟩, ⟨26, true, (130037/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819480767/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35902047/62750000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 28, 32, 33, 35, 36, 37, 38, 39, 42, 44, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 42, [62, 33, 8], ⟨138, true, (5137/15625)⟩⟩, ⟨.polynomial 44, [19, 58, 53], ⟨489, true, (165613/500000)⟩⟩, ⟨.polynomial 91, [24, 53], ⟨47, true, (111513/1000000)⟩⟩, ⟨.polynomial 49, [4], ⟨145, false, (140249/250000)⟩⟩, ⟨.polynomial 50, [19], ⟨135, false, (174859/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 17, 77, 36, 30, 28, 64], ⟨456, true, (172251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 18, 78, 37, 3, 28, 24], ⟨467, true, (78367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [57, 19, 79, 38, 10, 75, 5], ⟨469, true, (78059/200000)⟩⟩]
def state79 : List Endpoint := [⟨469, true, (78059/200000)⟩, ⟨467, true, (78367/500000)⟩, ⟨456, true, (172251/1000000)⟩, ⟨135, false, (174859/200000)⟩, ⟨145, false, (140249/250000)⟩, ⟨47, true, (111513/1000000)⟩, ⟨489, true, (165613/500000)⟩, ⟨138, true, (5137/15625)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [58, 20, 80, 39, 13, 21, 60], ⟨679, true, (22223/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 38, 33, 84, 82, 30, 64], ⟨169, true, (41711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 26, 84, 37, 83, 31, 65], ⟨179, true, (12497/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 44, 83, 86, 41, 37, 20], ⟨167, true, (81919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 6, 79, 81, 88, 26, 47], ⟨16, true, (20031/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [59, 70, 26, 35, 32, 11], ⟨478, true, (145283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 71, 18, 42, 48, 28, 87], ⟨17, true, (50421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 35, 77, 44, 51, 11], ⟨456, false, (39931/100000)⟩⟩]
def state80 : List Endpoint := [⟨456, false, (39931/100000)⟩, ⟨17, true, (50421/500000)⟩, ⟨478, true, (145283/1000000)⟩, ⟨16, true, (20031/200000)⟩, ⟨167, true, (81919/500000)⟩, ⟨179, true, (12497/100000)⟩, ⟨169, true, (41711/200000)⟩, ⟨679, true, (22223/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [59, 6, 77, 78, 79, 16], ⟨356, true, (1143/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [60, 7, 78, 79, 81, 34, 15], ⟨468, true, (4437/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [61, 8, 79, 80, 13, 73], ⟨156, false, (626081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 8, 76, 77, 1, 27, 25], ⟨678, true, (34789/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 72, 77, 6, 31, 53, 81], ⟨367, true, (104043/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 9, 75, 77, 36, 22, 32], ⟨347, true, (35097/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 31, 32, 78, 46, 9, 94], ⟨67, true, (150261/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 75, 76, 33, 86, 22, 44], ⟨137, true, (97117/250000)⟩⟩]
def state81 : List Endpoint := [⟨137, true, (97117/250000)⟩, ⟨67, true, (150261/1000000)⟩, ⟨347, true, (35097/200000)⟩, ⟨367, true, (104043/1000000)⟩, ⟨678, true, (34789/250000)⟩, ⟨156, false, (626081/1000000)⟩, ⟨468, true, (4437/31250)⟩, ⟨356, true, (1143/8000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨137, true, (97117/250000)⟩, ⟨67, true, (150261/1000000)⟩, ⟨347, true, (35097/200000)⟩, ⟨367, true, (104043/1000000)⟩, ⟨678, true, (34789/250000)⟩, ⟨356, true, (1143/8000)⟩, ⟨456, false, (39931/100000)⟩, ⟨17, true, (50421/500000)⟩, ⟨478, true, (145283/1000000)⟩, ⟨179, true, (12497/100000)⟩, ⟨169, true, (41711/200000)⟩, ⟨679, true, (22223/200000)⟩, ⟨469, true, (78059/200000)⟩, ⟨467, true, (78367/500000)⟩, ⟨456, true, (172251/1000000)⟩, ⟨138, true, (5137/15625)⟩, ⟨239, true, (346013/1000000)⟩, ⟨379, true, (67589/500000)⟩, ⟨568, true, (203669/1000000)⟩, ⟨268, true, (20231/200000)⟩, ⟨345, true, (25141/200000)⟩, ⟨357, true, (27573/200000)⟩, ⟨248, true, (149127/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨478, false, (1475523/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (10505929807/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 23, 26, 28, 31, 36, 39, 40, 43, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 56, [60, 1, 40], ⟨56, true, (336261/1000000)⟩⟩, ⟨.polynomial 96, [58, 52, 4], ⟨237, true, (290043/1000000)⟩⟩, ⟨.polynomial 59, [57, 55, 16], ⟨245, true, (358251/1000000)⟩⟩, ⟨.polynomial 60, [58, 54, 16], ⟨247, true, (171367/500000)⟩⟩, ⟨.polynomial 62, [55, 23, 8], ⟨278, true, (333311/1000000)⟩⟩, ⟨.polynomial 93, [7, 22, 48], ⟨349, true, (403663/1000000)⟩⟩, ⟨.polynomial 65, [54, 53, 16], ⟨139, true, (78911/200000)⟩⟩, ⟨.polynomial 66, [51, 50, 16], ⟨149, true, (31097/100000)⟩⟩]
def state82 : List Endpoint := [⟨149, true, (31097/100000)⟩, ⟨139, true, (78911/200000)⟩, ⟨349, true, (403663/1000000)⟩, ⟨278, true, (333311/1000000)⟩, ⟨247, true, (171367/500000)⟩, ⟨245, true, (358251/1000000)⟩, ⟨237, true, (290043/1000000)⟩, ⟨56, true, (336261/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 67, [16, 51, 46], ⟨489, true, (331283/1000000)⟩⟩, ⟨.polynomial 69, [49, 48, 20], ⟨569, true, (59423/200000)⟩⟩, ⟨.polynomial 4, [66, 64, 26, 32, 44], ⟨234, true, (132507/1000000)⟩⟩, ⟨.polynomial 70, [31, 26, 61, 60, 39], ⟨358, true, (146837/1000000)⟩⟩, ⟨.polynomial 94, [62, 5, 6, 27, 40], ⟨389, true, (117479/500000)⟩⟩, ⟨.polynomial 71, [2, 58, 10, 63, 40], ⟨248, true, (149151/1000000)⟩⟩, ⟨.polynomial 72, [10, 5, 0, 57, 49], ⟨478, true, (72683/500000)⟩⟩, ⟨.polynomial 74, [64, 60, 3, 61, 44], ⟨345, true, (62853/500000)⟩⟩]
def state83 : List Endpoint := [⟨345, true, (62853/500000)⟩, ⟨478, true, (72683/500000)⟩, ⟨248, true, (149151/1000000)⟩, ⟨389, true, (117479/500000)⟩, ⟨358, true, (146837/1000000)⟩, ⟨234, true, (132507/1000000)⟩, ⟨569, true, (59423/200000)⟩, ⟨489, true, (331283/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 75, [71, 6, 69, 28, 22], ⟨269, true, (80049/500000)⟩⟩, ⟨.polynomial 16, [13, 55, 12, 60, 48], ⟨279, true, (167111/1000000)⟩⟩, ⟨.polynomial 28, [4, 65, 9, 75, 72, 42, 52], ⟨346, true, (73777/500000)⟩⟩, ⟨.polynomial 95, [69, 28, 10, 19, 6, 63, 52], ⟨178, true, (48623/250000)⟩⟩, ⟨.polynomial 80, [69, 78, 46, 44, 45, 38, 57], ⟨168, true, (56901/500000)⟩⟩, ⟨.polynomial 32, [70, 59, 36, 60, 9, 30, 50], ⟨379, true, (33797/250000)⟩⟩, ⟨.polynomial 84, [79, 5, 69], ⟨239, true, (173049/500000)⟩⟩, ⟨.polynomial 39, [75, 5, 62], ⟨259, true, (353111/1000000)⟩⟩]
def state84 : List Endpoint := [⟨259, true, (353111/1000000)⟩, ⟨239, true, (173049/500000)⟩, ⟨379, true, (33797/250000)⟩, ⟨168, true, (56901/500000)⟩, ⟨178, true, (48623/250000)⟩, ⟨346, true, (73777/500000)⟩, ⟨279, true, (167111/1000000)⟩, ⟨269, true, (80049/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨259, true, (353111/1000000)⟩, ⟨239, true, (173049/500000)⟩, ⟨379, true, (33797/250000)⟩, ⟨168, true, (56901/500000)⟩, ⟨178, true, (48623/250000)⟩, ⟨346, true, (73777/500000)⟩, ⟨279, true, (167111/1000000)⟩, ⟨269, true, (80049/500000)⟩, ⟨345, true, (62853/500000)⟩, ⟨478, true, (72683/500000)⟩, ⟨248, true, (149151/1000000)⟩, ⟨358, true, (146837/1000000)⟩, ⟨149, true, (31097/100000)⟩, ⟨139, true, (78911/200000)⟩, ⟨247, true, (171367/500000)⟩, ⟨237, true, (290043/1000000)⟩, ⟨56, true, (336261/1000000)⟩, ⟨137, true, (97117/250000)⟩, ⟨356, true, (1143/8000)⟩, ⟨17, true, (50421/500000)⟩, ⟨357, true, (27573/200000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨489, false, (22151075863/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (309386209821/550000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 20, 22, 23, 24, 29, 31, 45, 47, 48, 54, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 74, 75, 76, 81, 82, 83, 85, 86] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 40, [20, 2, 29], ⟨359, true, (366053/1000000)⟩⟩, ⟨.polynomial 42, [36, 23, 4], ⟨138, true, (41097/125000)⟩⟩, ⟨.polynomial 44, [11, 35, 30], ⟨489, true, (165683/500000)⟩⟩, ⟨.polynomial 50, [11], ⟨135, false, (437147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [31, 22, 20, 46, 45, 17, 35], ⟨169, true, (208689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [31, 27, 45, 47, 24, 22, 9], ⟨167, true, (163877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [31, 39, 12, 20, 16, 3], ⟨478, true, (145399/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [31, 2, 41, 42, 3, 38], ⟨156, false, (3913/6250)⟩⟩]
def state85 : List Endpoint := [⟨156, false, (3913/6250)⟩, ⟨478, true, (145399/1000000)⟩, ⟨167, true, (163877/1000000)⟩, ⟨169, true, (208689/1000000)⟩, ⟨135, false, (437147/500000)⟩, ⟨489, true, (165683/500000)⟩, ⟨138, true, (41097/125000)⟩, ⟨359, true, (366053/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [31, 36, 41, 1, 13, 30, 42], ⟨367, true, (52023/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [1, 3, 39, 41, 20, 7, 31], ⟨378, true, (199/1250)⟩⟩]
def state86 : List Endpoint := [⟨378, true, (199/1250)⟩, ⟨367, true, (52023/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-173049/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-353111/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-366053/1000000),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-165683/500000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-199/1250),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-80049/500000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-171367/500000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-290043/1000000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-52023/500000),[])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor24 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-31097/100000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (173049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((173049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (353111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((353111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨359, true, (366053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((366053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (165683/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((165683/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (199/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((199/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (80049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((80049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (171367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((171367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (290043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((290043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (52023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((52023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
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
  · have he := hb (⟨149, true, (31097/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((31097/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123857/1000000),(114919/200000)), ((123623/1000000),(528741/1000000)), ((605651/1000000),(874459/1000000)), ((212237/500000),(874459/1000000)), ((605651/1000000),(874459/1000000)), ((212237/500000),(876143/1000000)), ((144853/500000),(729183/1000000)), ((123857/1000000),(468599/1000000)), ((7818/15625),(181623/250000)), ((28677/50000),(10501/12500)), ((48259/62500),1), ((134049/1000000),(264641/500000)), ((123623/1000000),(254393/500000)), ((91929/125000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(530397/1000000)), ((469603/1000000),(220/251)), ((23343/55000),(220/251)), ((91453/200000),(220/251)), ((23343/55000),(220/251)), ((283603/1000000),(36681/50000)), ((31/251),(237349/500000)), ((7818/15625),(73863/100000)), ((258709/500000),(220/251)), ((40973/62500),1), ((31/251),(136923/250000)), ((31/251),(255221/500000)), ((367693/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(530397/1000000)⟩, ⟨0,2,true,(469603/1000000)⟩, ⟨1,4,true,(91453/200000)⟩, ⟨2,10,true,(130089/200000)⟩, ⟨3,12,false,(255221/500000)⟩, ⟨4,11,false,(136923/250000)⟩, ⟨5,10,true,(40973/62500)⟩, ⟨6,6,true,(283603/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(530397/1000000)), ((75659/125000),(874839/1000000)), ((23343/55000),(220/251)), ((75659/125000),(220/251)), ((23343/55000),(220/251)), ((283603/1000000),(36681/50000)), ((31/251),(474673/1000000)), ((7818/15625),(364197/500000)), ((114701/200000),(168159/200000)), ((40973/62500),1), ((133453/1000000),(136923/250000)), ((31/251),(255221/500000)), ((367693/500000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(474673/1000000)⟩, ⟨8,9,false,(168159/200000)⟩, ⟨9,9,true,(114701/200000)⟩, ⟨10,4,true,(75659/125000)⟩, ⟨10,8,false,(364197/500000)⟩, ⟨11,2,true,(75659/125000)⟩, ⟨12,11,true,(133453/1000000)⟩, ⟨2,2,false,(874839/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(529877/1000000)), ((75659/125000),(874839/1000000)), ((23343/55000),(220/251)), ((605371/1000000),(220/251)), ((23343/55000),(220/251)), ((289593/1000000),(729533/1000000)), ((123779/1000000),(469567/1000000)), ((7818/15625),(364197/500000)), ((114701/200000),(168159/200000)), ((192869/250000),1), ((133453/1000000),(530637/1000000)), ((31/251),(255221/500000)), ((367693/500000),1)]
def cutGroup2 : List Cut := [⟨2,10,true,(192869/250000)⟩, ⟨4,11,false,(530637/1000000)⟩, ⟨13,7,true,(123779/1000000)⟩, ⟨14,1,false,(529877/1000000)⟩, ⟨15,6,true,(289593/1000000)⟩, ⟨16,6,false,(729533/1000000)⟩, ⟨7,7,false,(469567/1000000)⟩, ⟨10,4,true,(605371/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123779/1000000),(31657/55000)), ((123597/1000000),(529877/1000000)), ((605371/1000000),(874839/1000000)), ((23343/55000),(876221/1000000)), ((605371/1000000),(874839/1000000)), ((23343/55000),(876221/1000000)), ((289593/1000000),(729533/1000000)), ((123779/1000000),(469567/1000000)), ((7818/15625),(728311/1000000)), ((114701/200000),(168159/200000)), ((192869/250000),1), ((133453/1000000),(530637/1000000)), ((123597/1000000),(255221/500000)), ((367693/500000),1)]
def cutGroup3 : List Cut := [⟨10,8,false,(728311/1000000)⟩, ⟨11,2,true,(605371/1000000)⟩, ⟨11,4,false,(874839/1000000)⟩, ⟨17,0,true,(123779/1000000)⟩, ⟨18,3,false,(876221/1000000)⟩, ⟨19,5,false,(876221/1000000)⟩, ⟨20,12,true,(123597/1000000)⟩, ⟨21,1,true,(123597/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61897/500000),(574779/1000000)), ((123597/1000000),(528741/1000000)), ((605371/1000000),(874459/1000000)), ((212231/500000),(874839/1000000)), ((605371/1000000),(874839/1000000)), ((212231/500000),(876221/1000000)), ((289593/1000000),(729533/1000000)), ((123779/1000000),(469567/1000000)), ((7818/15625),(728311/1000000)), ((114701/200000),(168159/200000)), ((192869/250000),1), ((134049/1000000),(530637/1000000)), ((123597/1000000),(255221/500000)), ((367693/500000),1)]
def cutGroup4 : List Cut := [⟨22,3,false,(874839/1000000)⟩, ⟨23,3,true,(212231/500000)⟩, ⟨24,0,false,(574779/1000000)⟩, ⟨25,5,true,(212231/500000)⟩, ⟨26,0,true,(61897/500000)⟩, ⟨12,11,true,(134049/1000000)⟩, ⟨0,1,false,(528741/1000000)⟩, ⟨2,2,false,(874459/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61897/500000),(574779/1000000)), ((123597/1000000),(528741/1000000)), ((605371/1000000),(874459/1000000)), ((212231/500000),(874839/1000000)), ((605371/1000000),(874839/1000000)), ((212231/500000),(438103/500000)), ((144853/500000),(729183/1000000)), ((123857/1000000),(469567/1000000)), ((7818/15625),(728311/1000000)), ((114701/200000),(168159/200000)), ((48259/62500),1), ((134049/1000000),(264641/500000)), ((123597/1000000),(254393/500000)), ((91929/125000),1)]
def cutGroup5 : List Cut := [⟨2,10,true,(48259/62500)⟩, ⟨3,12,false,(254393/500000)⟩, ⟨4,11,false,(264641/500000)⟩, ⟨27,13,true,(91929/125000)⟩, ⟨28,5,false,(438103/500000)⟩, ⟨13,7,true,(123857/1000000)⟩, ⟨15,6,true,(144853/500000)⟩, ⟨16,6,false,(729183/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123857/1000000),(574779/1000000)), ((123597/1000000),(528741/1000000)), ((605651/1000000),(874459/1000000)), ((212231/500000),(874839/1000000)), ((605651/1000000),(874459/1000000)), ((212231/500000),(438103/500000)), ((144853/500000),(729183/1000000)), ((123857/1000000),(468599/1000000)), ((7818/15625),(181623/250000)), ((28677/50000),(10501/12500)), ((48259/62500),1), ((134049/1000000),(264641/500000)), ((123597/1000000),(254393/500000)), ((91929/125000),1)]
def cutGroup6 : List Cut := [⟨7,7,false,(468599/1000000)⟩, ⟨8,9,false,(10501/12500)⟩, ⟨9,9,true,(28677/50000)⟩, ⟨10,4,true,(605651/1000000)⟩, ⟨10,8,false,(181623/250000)⟩, ⟨11,2,true,(605651/1000000)⟩, ⟨11,4,false,(874459/1000000)⟩, ⟨17,0,true,(123857/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨19,5,false,(876143/1000000)⟩, ⟨20,12,true,(123623/1000000)⟩, ⟨21,1,true,(123623/1000000)⟩, ⟨22,3,false,(874459/1000000)⟩, ⟨23,3,true,(212237/500000)⟩, ⟨24,0,false,(114919/200000)⟩, ⟨25,5,true,(212237/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact coordinate_bounds p hbox hs hstate86


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-57315440639/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-888521869/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-337772659/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((29200730439/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((24546958291/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-115407200483/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17467655919/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-45542577561/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((21258542877/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((78016824231/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((83971080841/125000000000))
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

def seeds : List Endpoint := [⟨589, false, (170850329081/250000000000)⟩, ⟨159, false, (54015704967/125000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (666066288489/1000000000000)⟩, ⟨359, false, (187709/250000)⟩, ⟨358, false, (394349/1000000)⟩, ⟨357, false, (374107/1000000)⟩, ⟨135, false, (874459/1000000)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨259, false, (187709/250000)⟩, ⟨125, false, (415819702837/500000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨124, false, (218983704717/250000000000)⟩, ⟨245, false, (83971080841/125000000000)⟩, ⟨239, false, (187709/250000)⟩, ⟨235, false, (187709/250000)⟩, ⟨49, false, (838979824609/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨34, false, (104601721697/125000000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (125541/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (115407200483/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (321981020517/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (57315440639/200000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (170850329081/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((170850329081/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (54015704967/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((54015704967/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (33179630203/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((33179630203/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (338741782333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((338741782333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (578038087/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((578038087/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (287763/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((287763/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (287763/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((287763/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (666066288489/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((666066288489/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187709/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187709/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (394349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((394349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (374107/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((374107/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (203965680713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((203965680713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (432605716393/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((432605716393/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876377/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876377/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (52027062133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((52027062133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (187709/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((187709/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (415819702837/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((415819702837/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876377/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876377/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (288157562307/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((288157562307/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218983704717/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218983704717/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (83971080841/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((83971080841/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (187709/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187709/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187709/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187709/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (838979824609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((838979824609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (547151136237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((547151136237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (104601721697/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((104601721697/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (568993271001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((568993271001/1000000000000))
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
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (212237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-212237/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (115407200483/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-115407200483/500000000000))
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
    floor_seed hs (2,4,1) true (212237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-212237/500000))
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
    floor_seed hs (0,5,8) false (321981020517/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-321981020517/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (57315440639/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-57315440639/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 66, 40], ⟨125, true, (208407/500000)⟩⟩, ⟨.polynomial 1, [100, 90, 98, 96, 32], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [100, 67, 99, 73, 23], ⟨29, true, (20661/200000)⟩⟩, ⟨.polynomial 3, [81, 74, 80, 75, 18], ⟨234, true, (103253/1000000)⟩⟩, ⟨.polynomial 4, [78, 71, 75, 74, 26], ⟨269, true, (67351/500000)⟩⟩, ⟨.polynomial 5, [100, 64, 97, 66, 34], ⟨358, true, (14873/125000)⟩⟩, ⟨.polynomial 6, [64, 56, 63, 62, 13], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [3, 48, 78, 66, 20], ⟨248, true, (57209/500000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (57209/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (14873/125000)⟩, ⟨269, true, (67351/500000)⟩, ⟨234, true, (103253/1000000)⟩, ⟨29, true, (20661/200000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (208407/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 49, 67, 52, 21], ⟨148, true, (553/3125)⟩⟩, ⟨.polynomial 9, [104, 78, 96, 90, 40], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [107, 54, 93, 85, 26], ⟨14, true, (31437/250000)⟩⟩, ⟨.polynomial 11, [9, 50, 94, 69, 18], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [105, 81, 99, 91, 23], ⟨27, true, (140597/1000000)⟩⟩, ⟨.polynomial 13, [106, 51, 100, 65, 24], ⟨67, true, (94359/1000000)⟩⟩, ⟨.polynomial 14, [106, 61, 100, 73, 24], ⟨48, true, (14173/100000)⟩⟩, ⟨.polynomial 15, [12, 59, 98, 86, 40], ⟨129, true, (55641/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (55641/500000)⟩, ⟨48, true, (14173/100000)⟩, ⟨67, true, (94359/1000000)⟩, ⟨27, true, (140597/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (31437/250000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (553/3125)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 112, 0, 107, 87, 101, 37], ⟨69, true, (1439/12500)⟩⟩, ⟨.polynomial 17, [9, 0, 58, 113, 88, 99, 32], ⟨46, true, (118283/1000000)⟩⟩, ⟨.polynomial 18, [94, 100, 88, 3, 92, 104, 48], ⟨456, true, (121393/1000000)⟩⟩, ⟨.polynomial 19, [107, 11, 101, 95, 105, 93, 51], ⟨568, true, (63633/500000)⟩⟩, ⟨.polynomial 20, [76, 89, 72, 19, 75, 90, 44], ⟨167, true, (12213/125000)⟩⟩, ⟨.polynomial 21, [77, 88, 71, 20, 74, 91, 45], ⟨169, true, (60371/500000)⟩⟩, ⟨.polynomial 22, [55, 98, 63, 91, 64, 90, 39], ⟨478, true, (12959/125000)⟩⟩, ⟨.polynomial 23, [12, 13, 68, 118, 107, 84, 35], ⟨47, true, (106017/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (106017/1000000)⟩, ⟨478, true, (12959/125000)⟩, ⟨169, true, (60371/500000)⟩, ⟨167, true, (12213/125000)⟩, ⟨568, true, (63633/500000)⟩, ⟨456, true, (121393/1000000)⟩, ⟨46, true, (118283/1000000)⟩, ⟨69, true, (1439/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 74, 65, 104, 95, 75, 39], ⟨346, true, (23079/200000)⟩⟩, ⟨.polynomial 25, [96, 107, 115, 88, 22, 68, 57], ⟨689, true, (145067/1000000)⟩⟩, ⟨.polynomial 26, [84, 108, 14, 77, 24, 6, 54], ⟨168, true, (100713/1000000)⟩⟩, ⟨.polynomial 27, [102, 60, 71, 89, 11, 4, 46], ⟨178, true, (14703/100000)⟩⟩, ⟨.polynomial 28, [86, 61, 82, 64, 22, 62, 30], ⟨379, true, (122429/1000000)⟩⟩, ⟨.polynomial 29, [125, 11, 103], ⟨24, true, (304283/1000000)⟩⟩, ⟨.polynomial 30, [17, 117, 99], ⟨25, true, (326597/1000000)⟩⟩, ⟨.polynomial 31, [7, 118, 79], ⟨45, true, (292017/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (292017/1000000)⟩, ⟨25, true, (326597/1000000)⟩, ⟨24, true, (304283/1000000)⟩, ⟨379, true, (122429/1000000)⟩, ⟨178, true, (14703/100000)⟩, ⟨168, true, (100713/1000000)⟩, ⟨689, true, (145067/1000000)⟩, ⟨346, true, (23079/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (292017/1000000)⟩, ⟨25, true, (326597/1000000)⟩, ⟨24, true, (304283/1000000)⟩, ⟨379, true, (122429/1000000)⟩, ⟨178, true, (14703/100000)⟩, ⟨168, true, (100713/1000000)⟩, ⟨689, true, (145067/1000000)⟩, ⟨346, true, (23079/200000)⟩, ⟨47, true, (106017/1000000)⟩, ⟨478, true, (12959/125000)⟩, ⟨169, true, (60371/500000)⟩, ⟨167, true, (12213/125000)⟩, ⟨456, true, (121393/1000000)⟩, ⟨46, true, (118283/1000000)⟩, ⟨129, true, (55641/500000)⟩, ⟨67, true, (94359/1000000)⟩, ⟨27, true, (140597/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (31437/250000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (553/3125)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (14873/125000)⟩, ⟨269, true, (67351/500000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨159, false, (54015704967/125000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (666066288489/1000000000000)⟩, ⟨359, false, (187709/250000)⟩, ⟨135, false, (874459/1000000)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨125, false, (415819702837/500000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨124, false, (218983704717/250000000000)⟩, ⟨245, false, (83971080841/125000000000)⟩, ⟨239, false, (187709/250000)⟩, ⟨49, false, (838979824609/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (125541/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (115407200483/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 88, 90, 91, 92, 93, 94, 95, 96, 98, 101, 102, 103, 105, 106, 107, 110, 111, 112, 114, 115, 116, 119, 124, 126, 127, 128, 129, 131] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [90, 15, 56], ⟨56, true, (280359/1000000)⟩⟩, ⟨.polynomial 33, [87, 80, 22], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [84, 81, 14], ⟨245, true, (307393/1000000)⟩⟩, ⟨.polynomial 35, [78, 26, 9], ⟨289, true, (372769/1000000)⟩⟩, ⟨.polynomial 36, [23, 7, 58], ⟨359, true, (86643/250000)⟩⟩, ⟨.polynomial 37, [74, 73, 16], ⟨137, true, (35463/125000)⟩⟩, ⟨.polynomial 38, [75, 73, 11], ⟨138, true, (286713/1000000)⟩⟩, ⟨.polynomial 39, [76, 73, 17], ⟨139, true, (153371/500000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (153371/500000)⟩, ⟨138, true, (286713/1000000)⟩, ⟨137, true, (35463/125000)⟩, ⟨359, true, (86643/250000)⟩, ⟨289, true, (372769/1000000)⟩, ⟨245, true, (307393/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨56, true, (280359/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 67, 60], ⟨489, true, (36209/125000)⟩⟩, ⟨.polynomial 41, [67, 64, 13], ⟨158, true, (33303/100000)⟩⟩, ⟨.polynomial 42, [95, 51], ⟨234, true, (121823/1000000)⟩⟩, ⟨.polynomial 43, [28], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 44, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 45, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [65, 96, 27, 108, 64, 60], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 97, 28, 109, 106, 99, 86], ⟨368, true, (118069/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨234, true, (121823/1000000)⟩, ⟨158, true, (33303/100000)⟩, ⟨489, true, (36209/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 94, 106, 32, 109, 14], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 92, 104, 111, 17, 14, 80], ⟨456, true, (16057/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 93, 105, 112, 26, 99, 27], ⟨467, true, (16589/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 40, 18, 111, 107, 11, 76], ⟨169, true, (161527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 4, 107, 112, 38, 92, 40], ⟨146, true, (185227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 5, 108, 113, 110, 15, 25], ⟨167, true, (134597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 86, 112, 30, 110, 82, 79], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 79, 38, 113, 114, 45, 7], ⟨378, true, (143283/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (143283/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (134597/1000000)⟩, ⟨146, true, (185227/1000000)⟩, ⟨169, true, (161527/1000000)⟩, ⟨467, true, (16589/125000)⟩, ⟨456, true, (16057/100000)⟩, ⟨357, true, (34071/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [68, 90, 47, 110, 98, 0, 76], ⟨678, true, (125059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [68, 7, 104, 107, 75, 71], ⟨56, false, (594477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 8, 105, 108, 121, 44, 43], ⟨16, true, (99587/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 85, 104, 105, 16, 100, 99], ⟨347, true, (156699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 7, 97, 35, 124, 30, 123], ⟨26, true, (30063/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 88, 32, 1, 17, 47, 117], ⟨17, true, (19921/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 88, 24, 13, 126, 31, 125], ⟨27, true, (84393/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [64, 85, 34, 14, 102, 94, 22], ⟨478, true, (128697/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (128697/1000000)⟩, ⟨27, true, (84393/500000)⟩, ⟨17, true, (19921/200000)⟩, ⟨26, true, (30063/250000)⟩, ⟨347, true, (156699/1000000)⟩, ⟨16, true, (99587/1000000)⟩, ⟨56, false, (594477/1000000)⟩, ⟨678, true, (125059/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (128697/1000000)⟩, ⟨27, true, (84393/500000)⟩, ⟨17, true, (19921/200000)⟩, ⟨26, true, (30063/250000)⟩, ⟨16, true, (99587/1000000)⟩, ⟨56, false, (594477/1000000)⟩, ⟨678, true, (125059/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (134597/1000000)⟩, ⟨169, true, (161527/1000000)⟩, ⟨467, true, (16589/125000)⟩, ⟨456, true, (16057/100000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (121823/1000000)⟩, ⟨158, true, (33303/100000)⟩, ⟨489, true, (36209/125000)⟩, ⟨139, true, (153371/500000)⟩, ⟨138, true, (286713/1000000)⟩, ⟨359, true, (86643/250000)⟩, ⟨289, true, (372769/1000000)⟩, ⟨56, true, (280359/1000000)⟩, ⟨379, true, (122429/1000000)⟩, ⟨168, true, (100713/1000000)⟩, ⟨46, true, (118283/1000000)⟩, ⟨129, true, (55641/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨148, true, (553/3125)⟩, ⟨358, true, (14873/125000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨159, false, (54015704967/125000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (666066288489/1000000000000)⟩, ⟨359, false, (187709/250000)⟩, ⟨135, false, (874459/1000000)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨124, false, (218983704717/250000000000)⟩, ⟨245, false, (83971080841/125000000000)⟩, ⟨239, false, (187709/250000)⟩, ⟨49, false, (838979824609/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (125541/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 28, 31, 35, 37, 45, 46, 49, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 107, 108, 110, 111, 112, 114, 115, 116, 118, 119, 120, 122, 124, 125, 127, 128] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [39, 25, 13, 72, 24, 7, 58], ⟨679, true, (101893/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [39, 10, 72, 73, 74, 22], ⟨356, true, (140251/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [40, 11, 73, 74, 76, 31, 20], ⟨468, true, (16353/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [41, 12, 74, 75, 33, 20, 62], ⟨568, true, (169401/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [42, 13, 75, 76, 44, 36], ⟨569, false, (15167/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 69, 71, 74, 31, 28, 9], ⟨67, true, (131819/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [40, 64, 71, 6, 87, 28], ⟨279, true, (73219/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [2, 6, 67, 69, 75, 4, 25], ⟨478, true, (64473/500000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (64473/500000)⟩, ⟨279, true, (73219/500000)⟩, ⟨67, true, (131819/1000000)⟩, ⟨569, false, (15167/25000)⟩, ⟨568, true, (169401/1000000)⟩, ⟨468, true, (16353/125000)⟩, ⟨356, true, (140251/1000000)⟩, ⟨679, true, (101893/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 66, 68, 69, 81, 28, 27], ⟨137, true, (344863/1000000)⟩⟩, ⟨.polynomial 46, [90, 66], ⟨49, true, (322933/1000000)⟩⟩, ⟨.polynomial 47, [100, 63], ⟨58, true, (199877/500000)⟩⟩, ⟨.polynomial 48, [14, 37, 93], ⟨24, true, (66307/200000)⟩⟩, ⟨.polynomial 49, [13, 100, 91], ⟨25, true, (177393/500000)⟩⟩, ⟨.polynomial 50, [102, 99, 26], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 51, [102, 8, 76], ⟨56, true, (317819/1000000)⟩⟩, ⟨.polynomial 52, [100, 95, 13], ⟨235, true, (326251/1000000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (326251/1000000)⟩, ⟨56, true, (317819/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (177393/500000)⟩, ⟨24, true, (66307/200000)⟩, ⟨58, true, (199877/500000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (344863/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [98, 96, 27], ⟨245, true, (34657/100000)⟩⟩, ⟨.polynomial 54, [99, 95, 27], ⟨247, true, (39839/125000)⟩⟩, ⟨.polynomial 55, [98, 95, 14], ⟨258, true, (355401/1000000)⟩⟩, ⟨.polynomial 56, [98, 12, 79], ⟨259, true, (166219/500000)⟩⟩, ⟨.polynomial 57, [98, 97, 26], ⟨278, true, (311059/1000000)⟩⟩, ⟨.polynomial 58, [33, 45, 81], ⟨359, true, (351713/1000000)⟩⟩, ⟨.polynomial 59, [94, 35, 47], ⟨138, true, (155891/500000)⟩⟩, ⟨.polynomial 60, [95, 94, 32], ⟨139, true, (347527/1000000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (347527/1000000)⟩, ⟨138, true, (155891/500000)⟩, ⟨359, true, (351713/1000000)⟩, ⟨278, true, (311059/1000000)⟩, ⟨259, true, (166219/500000)⟩, ⟨258, true, (355401/1000000)⟩, ⟨247, true, (39839/125000)⟩, ⟨245, true, (34657/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [90, 89, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 62, [17, 90, 83], ⟨489, true, (157473/500000)⟩⟩, ⟨.polynomial 63, [90, 88, 34], ⟨156, true, (320597/1000000)⟩⟩, ⟨.polynomial 1, [119, 55, 118, 117, 83], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [16, 55, 119, 109, 76], ⟨29, true, (57901/500000)⟩⟩, ⟨.polynomial 4, [111, 9, 110, 109, 78], ⟨269, true, (1421/10000)⟩⟩, ⟨.polynomial 64, [106, 7, 104, 103, 45], ⟨358, true, (28761/200000)⟩⟩, ⟨.polynomial 6, [104, 102, 9, 103, 69], ⟨356, true, (140943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (140943/1000000)⟩, ⟨358, true, (28761/200000)⟩, ⟨269, true, (1421/10000)⟩, ⟨29, true, (57901/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (320597/1000000)⟩, ⟨489, true, (157473/500000)⟩, ⟨149, true, (304069/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [48, 100, 15, 106, 46], ⟨248, true, (71177/500000)⟩⟩, ⟨.polynomial 66, [15, 7, 0, 98, 79], ⟨478, true, (64821/500000)⟩⟩, ⟨.polynomial 67, [109, 102, 108, 104, 48], ⟨148, true, (1069/5000)⟩⟩, ⟨.polynomial 9, [125, 114, 123, 19, 91], ⟨357, true, (17189/125000)⟩⟩, ⟨.polynomial 68, [109, 104, 5, 106, 69], ⟨345, true, (63089/500000)⟩⟩, ⟨.polynomial 10, [128, 12, 124, 120, 82], ⟨14, true, (130229/1000000)⟩⟩, ⟨.polynomial 11, [10, 101, 125, 111, 76], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 69, [21, 97, 18, 104, 74], ⟨279, true, (158317/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (158317/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (130229/1000000)⟩, ⟨345, true, (63089/500000)⟩, ⟨357, true, (17189/125000)⟩, ⟨148, true, (1069/5000)⟩, ⟨478, true, (64821/500000)⟩, ⟨248, true, (71177/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (158317/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (130229/1000000)⟩, ⟨345, true, (63089/500000)⟩, ⟨357, true, (17189/125000)⟩, ⟨148, true, (1069/5000)⟩, ⟨478, true, (64821/500000)⟩, ⟨248, true, (71177/500000)⟩, ⟨356, true, (140943/1000000)⟩, ⟨358, true, (28761/200000)⟩, ⟨269, true, (1421/10000)⟩, ⟨29, true, (57901/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (320597/1000000)⟩, ⟨489, true, (157473/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (347527/1000000)⟩, ⟨138, true, (155891/500000)⟩, ⟨359, true, (351713/1000000)⟩, ⟨278, true, (311059/1000000)⟩, ⟨258, true, (355401/1000000)⟩, ⟨247, true, (39839/125000)⟩, ⟨245, true, (34657/100000)⟩, ⟨56, true, (317819/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (177393/500000)⟩, ⟨58, true, (199877/500000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (344863/1000000)⟩, ⟨67, true, (131819/1000000)⟩, ⟨569, false, (15167/25000)⟩, ⟨568, true, (169401/1000000)⟩, ⟨468, true, (16353/125000)⟩, ⟨27, true, (84393/500000)⟩, ⟨17, true, (19921/200000)⟩, ⟨26, true, (30063/250000)⟩, ⟨16, true, (99587/1000000)⟩, ⟨56, false, (594477/1000000)⟩, ⟨678, true, (125059/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨379, true, (122429/1000000)⟩, ⟨46, true, (118283/1000000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (874459/1000000)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨124, false, (218983704717/250000000000)⟩, ⟨245, false, (83971080841/125000000000)⟩, ⟨239, false, (187709/250000)⟩, ⟨49, false, (838979824609/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 34, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 53, 54, 55, 64, 66, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 15, [11, 15, 94, 88, 62], ⟨129, true, (59449/500000)⟩⟩, ⟨.polynomial 16, [16, 36, 0, 45, 89, 37, 60], ⟨69, true, (136701/1000000)⟩⟩, ⟨.polynomial 17, [9, 0, 16, 37, 90, 95, 57], ⟨46, true, (69533/500000)⟩⟩, ⟨.polynomial 70, [75, 99, 19, 26, 21, 39, 55], ⟨69, true, (44063/250000)⟩⟩, ⟨.polynomial 71, [81, 96, 13, 93, 87, 91, 45], ⟨268, true, (50117/500000)⟩⟩, ⟨.polynomial 23, [7, 9, 80, 102, 39, 8, 57], ⟨47, true, (108659/1000000)⟩⟩, ⟨.polynomial 24, [13, 86, 20, 98, 94, 46, 61], ⟨346, true, (71013/500000)⟩⟩, ⟨.polynomial 72, [93, 21, 26, 83, 27, 81, 64], ⟨578, true, (20829/200000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (20829/200000)⟩, ⟨346, true, (71013/500000)⟩, ⟨47, true, (108659/1000000)⟩, ⟨268, true, (50117/500000)⟩, ⟨69, true, (44063/250000)⟩, ⟨46, true, (69533/500000)⟩, ⟨69, true, (136701/1000000)⟩, ⟨129, true, (59449/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [85, 36, 17, 83, 91, 81, 49], ⟨178, true, (176781/1000000)⟩⟩, ⟨.polynomial 26, [91, 102, 10, 49, 21, 40, 74], ⟨168, true, (5467/50000)⟩⟩, ⟨.polynomial 74, [13, 0, 89, 50, 92, 42, 52], ⟨568, true, (47687/250000)⟩⟩, ⟨.polynomial 75, [108, 50, 12, 54, 23, 81, 63], ⟨79, true, (30083/250000)⟩⟩, ⟨.polynomial 28, [94, 81, 29, 82, 21, 51, 58], ⟨379, true, (66617/500000)⟩⟩, ⟨.polynomial 29, [48, 10, 102], ⟨24, true, (176159/500000)⟩⟩, ⟨.polynomial 76, [110, 11, 7], ⟨34, true, (93523/250000)⟩⟩, ⟨.polynomial 77, [111, 11, 95], ⟨39, true, (90563/250000)⟩⟩]
def state14 : List Endpoint := [⟨39, true, (90563/250000)⟩, ⟨34, true, (93523/250000)⟩, ⟨24, true, (176159/500000)⟩, ⟨379, true, (66617/500000)⟩, ⟨79, true, (30083/250000)⟩, ⟨568, true, (47687/250000)⟩, ⟨168, true, (5467/50000)⟩, ⟨178, true, (176781/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [10, 111, 94], ⟨45, true, (294659/1000000)⟩⟩, ⟨.polynomial 33, [109, 104, 25], ⟨235, true, (326943/1000000)⟩⟩, ⟨.polynomial 78, [105, 13, 7], ⟨258, true, (191991/500000)⟩⟩, ⟨.polynomial 79, [105, 19, 89], ⟨259, true, (344317/1000000)⟩⟩, ⟨.polynomial 80, [105, 15, 58], ⟨278, true, (318293/1000000)⟩⟩, ⟨.polynomial 36, [25, 8, 91], ⟨359, true, (181873/500000)⟩⟩, ⟨.polynomial 38, [103, 62, 12], ⟨138, true, (320409/1000000)⟩⟩, ⟨.polynomial 40, [29, 97, 92], ⟨489, true, (157821/500000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (157821/500000)⟩, ⟨138, true, (320409/1000000)⟩, ⟨359, true, (181873/500000)⟩, ⟨278, true, (318293/1000000)⟩, ⟨259, true, (344317/1000000)⟩, ⟨258, true, (191991/500000)⟩, ⟨235, true, (326943/1000000)⟩, ⟨45, true, (294659/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [97, 16, 15], ⟨158, true, (186963/500000)⟩⟩, ⟨.polynomial 81, [17, 95, 94], ⟨589, true, (58029/200000)⟩⟩, ⟨.polynomial 43, [27], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 45, [30], ⟨135, false, (436911/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [96, 117, 25, 63, 52, 119, 111], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [96, 115, 124, 62, 126, 11], ⟨357, true, (27521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [97, 116, 125, 63, 56, 11], ⟨578, true, (105633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [97, 26, 124, 66, 14, 53, 108], ⟨456, true, (169969/1000000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (169969/1000000)⟩, ⟨578, true, (105633/1000000)⟩, ⟨357, true, (27521/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (436911/500000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (58029/200000)⟩, ⟨158, true, (186963/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 27, 125, 67, 34, 122, 37], ⟨146, true, (12249/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 28, 126, 68, 27, 54, 39], ⟨467, true, (73713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [100, 29, 127, 69, 61, 122, 10], ⟨469, true, (378767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [101, 30, 128, 70, 23, 35, 104], ⟨679, true, (10849/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 44, 59, 132, 130, 52, 108], ⟨169, true, (92753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [101, 8, 130, 133, 71, 65, 28], ⟨167, true, (154409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [101, 116, 133, 32, 132, 53, 110], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [76, 110, 68, 134, 24, 42, 32], ⟨347, true, (2093/12500)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (2093/12500)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (154409/1000000)⟩, ⟨169, true, (92753/500000)⟩, ⟨679, true, (10849/100000)⟩, ⟨469, true, (378767/1000000)⟩, ⟨467, true, (73713/500000)⟩, ⟨146, true, (12249/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (2093/12500)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (154409/1000000)⟩, ⟨169, true, (92753/500000)⟩, ⟨679, true, (10849/100000)⟩, ⟨469, true, (378767/1000000)⟩, ⟨467, true, (73713/500000)⟩, ⟨146, true, (12249/62500)⟩, ⟨456, true, (169969/1000000)⟩, ⟨578, true, (105633/1000000)⟩, ⟨357, true, (27521/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (436911/500000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (58029/200000)⟩, ⟨158, true, (186963/500000)⟩, ⟨489, true, (157821/500000)⟩, ⟨138, true, (320409/1000000)⟩, ⟨359, true, (181873/500000)⟩, ⟨278, true, (318293/1000000)⟩, ⟨259, true, (344317/1000000)⟩, ⟨39, true, (90563/250000)⟩, ⟨24, true, (176159/500000)⟩, ⟨379, true, (66617/500000)⟩, ⟨168, true, (5467/50000)⟩, ⟨178, true, (176781/1000000)⟩, ⟨346, true, (71013/500000)⟩, ⟨268, true, (50117/500000)⟩, ⟨69, true, (44063/250000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (130229/1000000)⟩, ⟨345, true, (63089/500000)⟩, ⟨148, true, (1069/5000)⟩, ⟨248, true, (71177/500000)⟩, ⟨356, true, (140943/1000000)⟩, ⟨358, true, (28761/200000)⟩, ⟨269, true, (1421/10000)⟩, ⟨156, true, (320597/1000000)⟩, ⟨139, true, (347527/1000000)⟩, ⟨56, true, (317819/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (177393/500000)⟩, ⟨137, true, (344863/1000000)⟩, ⟨67, true, (131819/1000000)⟩, ⟨569, false, (15167/25000)⟩, ⟨56, false, (594477/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨245, false, (83971080841/125000000000)⟩, ⟨239, false, (187709/250000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 30, 31, 33, 35, 36, 41, 42, 43, 45, 47, 48, 49, 50, 53, 56, 63, 64, 65, 68, 69, 70, 77, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [45, 70, 43, 94, 40, 35, 11], ⟨378, true, (77487/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [63, 80, 37, 92, 20, 0, 69], ⟨678, true, (66317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 10, 88, 90, 99, 32, 31], ⟨16, true, (20049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 11, 89, 91, 90, 23], ⟨269, true, (28749/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 11, 84, 30, 102, 26, 101], ⟨26, true, (7903/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 78, 28, 5, 18, 35, 98], ⟨17, true, (100801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 43, 86, 40, 52, 59], ⟨456, false, (415387/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 79, 49, 17, 105, 48, 104], ⟨27, true, (49079/250000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (49079/250000)⟩, ⟨456, false, (415387/1000000)⟩, ⟨17, true, (100801/1000000)⟩, ⟨26, true, (7903/62500)⟩, ⟨269, true, (28749/200000)⟩, ⟨16, true, (20049/200000)⟩, ⟨678, true, (66317/500000)⟩, ⟨378, true, (77487/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 11, 87, 88, 89, 26], ⟨356, true, (28513/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 12, 88, 89, 91, 41, 25], ⟨468, true, (13929/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [64, 13, 89, 90, 22, 81], ⟨156, false, (78217/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [65, 14, 90, 91, 46, 26, 25], ⟨568, true, (38909/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 14, 82, 84, 43, 95, 38], ⟨347, true, (172867/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 38, 22, 85, 52, 10, 105], ⟨67, true, (35459/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [58, 18, 83, 84, 90, 4, 30], ⟨478, true, (5369/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [63, 83, 84, 24, 111, 55, 36], ⟨37, true, (2929/8000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (2929/8000)⟩, ⟨478, true, (5369/40000)⟩, ⟨67, true, (35459/250000)⟩, ⟨347, true, (172867/1000000)⟩, ⟨568, true, (38909/200000)⟩, ⟨156, false, (78217/125000)⟩, ⟨468, true, (13929/100000)⟩, ⟨356, true, (28513/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 84, 85, 25, 97, 33, 54], ⟨137, true, (4693/12500)⟩⟩, ⟨.polynomial 50, [112, 109, 28], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 51, [112, 4, 88], ⟨56, true, (81959/250000)⟩⟩, ⟨.polynomial 52, [110, 105, 10], ⟨235, true, (65713/200000)⟩⟩, ⟨.polynomial 82, [111, 16, 99], ⟨239, true, (65949/200000)⟩⟩, ⟨.polynomial 53, [109, 107, 29], ⟨245, true, (355969/1000000)⟩⟩, ⟨.polynomial 54, [110, 106, 28], ⟨247, true, (166713/500000)⟩⟩, ⟨.polynomial 55, [109, 50, 11], ⟨258, true, (387779/1000000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (387779/1000000)⟩, ⟨247, true, (166713/500000)⟩, ⟨245, true, (355969/1000000)⟩, ⟨239, true, (65949/200000)⟩, ⟨235, true, (65713/200000)⟩, ⟨56, true, (81959/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (4693/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨258, true, (387779/1000000)⟩, ⟨247, true, (166713/500000)⟩, ⟨245, true, (355969/1000000)⟩, ⟨239, true, (65949/200000)⟩, ⟨235, true, (65713/200000)⟩, ⟨56, true, (81959/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (4693/12500)⟩, ⟨37, true, (2929/8000)⟩, ⟨478, true, (5369/40000)⟩, ⟨347, true, (172867/1000000)⟩, ⟨568, true, (38909/200000)⟩, ⟨468, true, (13929/100000)⟩, ⟨27, true, (49079/250000)⟩, ⟨456, false, (415387/1000000)⟩, ⟨17, true, (100801/1000000)⟩, ⟨26, true, (7903/62500)⟩, ⟨16, true, (20049/200000)⟩, ⟨678, true, (66317/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (154409/1000000)⟩, ⟨169, true, (92753/500000)⟩, ⟨679, true, (10849/100000)⟩, ⟨469, true, (378767/1000000)⟩, ⟨146, true, (12249/62500)⟩, ⟨357, true, (27521/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (436911/500000)⟩, ⟨379, true, (66617/500000)⟩, ⟨168, true, (5467/50000)⟩, ⟨346, true, (71013/500000)⟩, ⟨268, true, (50117/500000)⟩, ⟨69, true, (44063/250000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (63089/500000)⟩, ⟨248, true, (71177/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨478, false, (578038087/1562500000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 34, 35, 36, 47, 48, 50, 51, 52, 53, 55, 57, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [70, 31, 18], ⟨278, true, (81467/250000)⟩⟩, ⟨.polynomial 83, [31, 68, 25], ⟨134, true, (43101/100000)⟩⟩, ⟨.polynomial 84, [12, 30, 62], ⟨349, true, (399101/1000000)⟩⟩, ⟨.polynomial 58, [28, 31, 59], ⟨359, true, (363839/1000000)⟩⟩, ⟨.polynomial 59, [71, 30, 33], ⟨138, true, (80947/250000)⟩⟩, ⟨.polynomial 60, [72, 71, 26], ⟨139, true, (185753/500000)⟩⟩, ⟨.polynomial 61, [67, 66, 25], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 62, [16, 67, 62], ⟨489, true, (12809/40000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (12809/40000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (185753/500000)⟩, ⟨138, true, (80947/250000)⟩, ⟨359, true, (363839/1000000)⟩, ⟨349, true, (399101/1000000)⟩, ⟨134, true, (43101/100000)⟩, ⟨278, true, (81467/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [67, 65, 28], ⟨156, true, (340409/1000000)⟩⟩, ⟨.polynomial 85, [66, 65, 31], ⟨569, true, (29449/100000)⟩⟩, ⟨.polynomial 1, [94, 43, 93, 92, 63], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 3, [87, 84, 14, 46, 57], ⟨234, true, (15901/125000)⟩⟩, ⟨.polynomial 64, [46, 7, 81, 80, 49], ⟨358, true, (146181/1000000)⟩⟩, ⟨.polynomial 86, [82, 7, 10, 8, 50], ⟨389, true, (56787/250000)⟩⟩, ⟨.polynomial 6, [82, 80, 10, 81, 57], ⟨356, true, (71289/500000)⟩⟩, ⟨.polynomial 65, [3, 78, 17, 84, 51], ⟨248, true, (146847/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (146847/1000000)⟩, ⟨356, true, (71289/500000)⟩, ⟨389, true, (56787/250000)⟩, ⟨358, true, (146181/1000000)⟩, ⟨234, true, (15901/125000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (29449/100000)⟩, ⟨156, true, (340409/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [17, 8, 0, 76, 64], ⟨478, true, (27483/200000)⟩⟩, ⟨.polynomial 67, [15, 80, 86, 82, 53], ⟨148, true, (215787/1000000)⟩⟩, ⟨.polynomial 9, [100, 89, 98, 22, 71], ⟨357, true, (137823/1000000)⟩⟩, ⟨.polynomial 68, [87, 82, 6, 84, 58], ⟨345, true, (126977/1000000)⟩⟩, ⟨.polynomial 10, [103, 13, 99, 95, 67], ⟨14, true, (130833/1000000)⟩⟩, ⟨.polynomial 11, [10, 79, 100, 89, 64], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 87, [96, 12, 94, 45, 36], ⟨269, true, (150733/1000000)⟩⟩, ⟨.polynomial 69, [24, 78, 22, 83, 64], ⟨279, true, (165739/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (165739/1000000)⟩, ⟨269, true, (150733/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (130833/1000000)⟩, ⟨345, true, (126977/1000000)⟩, ⟨357, true, (137823/1000000)⟩, ⟨148, true, (215787/1000000)⟩, ⟨478, true, (27483/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [8, 56, 16, 40, 97, 102, 70], ⟨46, true, (149383/1000000)⟩⟩, ⟨.polynomial 70, [83, 106, 19, 30, 21, 42, 52], ⟨69, true, (191017/1000000)⟩⟩, ⟨.polynomial 71, [89, 103, 13, 100, 95, 98, 62], ⟨268, true, (25239/250000)⟩⟩, ⟨.polynomial 23, [6, 8, 88, 109, 42, 7, 54], ⟨47, true, (13643/125000)⟩⟩, ⟨.polynomial 24, [12, 94, 20, 105, 101, 54, 74], ⟨346, true, (145739/1000000)⟩⟩, ⟨.polynomial 72, [100, 21, 28, 91, 29, 89, 77], ⟨578, true, (109713/1000000)⟩⟩, ⟨.polynomial 88, [99, 49, 22, 37, 16, 91, 74], ⟨178, true, (23387/125000)⟩⟩, ⟨.polynomial 26, [99, 109, 9, 57, 20, 42, 82], ⟨168, true, (56437/500000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (56437/500000)⟩, ⟨178, true, (23387/125000)⟩, ⟨578, true, (109713/1000000)⟩, ⟨346, true, (145739/1000000)⟩, ⟨47, true, (13643/125000)⟩, ⟨268, true, (25239/250000)⟩, ⟨69, true, (191017/1000000)⟩, ⟨46, true, (149383/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [12, 0, 97, 58, 100, 44, 69], ⟨568, true, (50237/250000)⟩⟩, ⟨.polynomial 89, [15, 99, 28, 56, 102, 54, 70], ⟨689, true, (221859/1000000)⟩⟩, ⟨.polynomial 75, [116, 53, 12, 62, 23, 90, 61], ⟨79, true, (24889/200000)⟩⟩, ⟨.polynomial 28, [103, 90, 30, 91, 22, 54, 74], ⟨379, true, (67757/500000)⟩⟩, ⟨.polynomial 29, [52, 11, 110], ⟨24, true, (368831/1000000)⟩⟩, ⟨.polynomial 77, [118, 11, 103], ⟨39, true, (377017/1000000)⟩⟩, ⟨.polynomial 31, [10, 118, 102], ⟨45, true, (36893/125000)⟩⟩, ⟨.polynomial 90, [11, 4, 99], ⟨49, true, (326589/1000000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (326589/1000000)⟩, ⟨45, true, (36893/125000)⟩, ⟨39, true, (377017/1000000)⟩, ⟨24, true, (368831/1000000)⟩, ⟨379, true, (67757/500000)⟩, ⟨79, true, (24889/200000)⟩, ⟨689, true, (221859/1000000)⟩, ⟨568, true, (50237/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨49, true, (326589/1000000)⟩, ⟨45, true, (36893/125000)⟩, ⟨39, true, (377017/1000000)⟩, ⟨24, true, (368831/1000000)⟩, ⟨379, true, (67757/500000)⟩, ⟨79, true, (24889/200000)⟩, ⟨689, true, (221859/1000000)⟩, ⟨568, true, (50237/250000)⟩, ⟨168, true, (56437/500000)⟩, ⟨178, true, (23387/125000)⟩, ⟨578, true, (109713/1000000)⟩, ⟨346, true, (145739/1000000)⟩, ⟨47, true, (13643/125000)⟩, ⟨268, true, (25239/250000)⟩, ⟨69, true, (191017/1000000)⟩, ⟨46, true, (149383/1000000)⟩, ⟨279, true, (165739/1000000)⟩, ⟨269, true, (150733/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (130833/1000000)⟩, ⟨345, true, (126977/1000000)⟩, ⟨357, true, (137823/1000000)⟩, ⟨148, true, (215787/1000000)⟩, ⟨478, true, (27483/200000)⟩, ⟨248, true, (146847/1000000)⟩, ⟨356, true, (71289/500000)⟩, ⟨156, true, (340409/1000000)⟩, ⟨139, true, (185753/500000)⟩, ⟨247, true, (166713/500000)⟩, ⟨245, true, (355969/1000000)⟩, ⟨56, true, (81959/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (4693/12500)⟩, ⟨37, true, (2929/8000)⟩, ⟨347, true, (172867/1000000)⟩, ⟨27, true, (49079/250000)⟩, ⟨17, true, (100801/1000000)⟩, ⟨26, true, (7903/62500)⟩, ⟨146, true, (12249/62500)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 31, 34, 41, 42, 45, 46, 47, 48, 50, 53, 55, 56, 64, 66, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [80, 75, 25], ⟨235, true, (164289/500000)⟩⟩, ⟨.polynomial 91, [81, 18, 70], ⟨239, true, (336733/1000000)⟩⟩, ⟨.polynomial 78, [77, 15, 9], ⟨258, true, (49363/125000)⟩⟩, ⟨.polynomial 92, [14, 73, 41], ⟨134, true, (434723/1000000)⟩⟩, ⟨.polynomial 36, [25, 8, 63], ⟨359, true, (366337/1000000)⟩⟩, ⟨.polynomial 38, [75, 44, 13], ⟨138, true, (163661/500000)⟩⟩, ⟨.polynomial 40, [29, 69, 64], ⟨489, true, (64683/200000)⟩⟩, ⟨.polynomial 43, [25], ⟨13, true, (10811/100000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (10811/100000)⟩, ⟨489, true, (64683/200000)⟩, ⟨138, true, (163661/500000)⟩, ⟨359, true, (366337/1000000)⟩, ⟨134, true, (434723/1000000)⟩, ⟨258, true, (49363/125000)⟩, ⟨239, true, (336733/1000000)⟩, ⟨235, true, (164289/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [4], ⟨145, false, (565277/1000000)⟩⟩, ⟨.polynomial 45, [29], ⟨135, false, (873023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 87, 25, 47, 41, 89, 82], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 85, 94, 46, 96, 10], ⟨357, true, (5513/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 25, 93, 49, 13, 41, 78], ⟨456, true, (171847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 26, 94, 50, 32, 91, 35], ⟨146, true, (197707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 27, 95, 51, 26, 42, 37], ⟨467, true, (38021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [70, 28, 96, 52, 15, 91, 8], ⟨469, true, (384549/1000000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (384549/1000000)⟩, ⟨467, true, (38021/250000)⟩, ⟨146, true, (197707/1000000)⟩, ⟨456, true, (171847/1000000)⟩, ⟨357, true, (5513/40000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (873023/1000000)⟩, ⟨145, false, (565277/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [71, 29, 97, 53, 21, 32, 74], ⟨679, true, (27617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 42, 47, 101, 99, 44, 78], ⟨169, true, (49353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 6, 101, 51, 100, 45, 79], ⟨179, true, (122619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 8, 100, 103, 55, 51, 28], ⟨167, true, (162149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [72, 5, 93, 97, 106, 39, 56], ⟨16, true, (100363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [72, 84, 37, 49, 45, 14], ⟨478, true, (138629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [63, 8, 92, 33, 109, 25, 108], ⟨26, true, (64289/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 86, 27, 57, 15, 42, 105], ⟨17, true, (50503/500000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (50503/500000)⟩, ⟨26, true, (64289/500000)⟩, ⟨478, true, (138629/1000000)⟩, ⟨16, true, (100363/1000000)⟩, ⟨167, true, (162149/1000000)⟩, ⟨179, true, (122619/1000000)⟩, ⟨169, true, (49353/250000)⟩, ⟨679, true, (27617/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 50, 94, 49, 64, 15], ⟨456, false, (403963/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 7, 94, 95, 96, 20], ⟨356, true, (71457/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [72, 8, 95, 96, 98, 48, 19], ⟨468, true, (28121/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [73, 9, 96, 97, 17, 88], ⟨156, false, (9768/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [73, 9, 91, 92, 1, 36, 34], ⟨678, true, (136393/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 87, 92, 7, 40, 18, 98], ⟨367, true, (104207/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 10, 90, 92, 50, 26, 41], ⟨347, true, (175549/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 40, 41, 93, 61, 10, 112], ⟨67, true, (73471/500000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (73471/500000)⟩, ⟨347, true, (175549/1000000)⟩, ⟨367, true, (104207/1000000)⟩, ⟨678, true, (136393/1000000)⟩, ⟨156, false, (9768/15625)⟩, ⟨468, true, (28121/200000)⟩, ⟨356, true, (71457/500000)⟩, ⟨456, false, (403963/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨67, true, (73471/500000)⟩, ⟨347, true, (175549/1000000)⟩, ⟨367, true, (104207/1000000)⟩, ⟨678, true, (136393/1000000)⟩, ⟨468, true, (28121/200000)⟩, ⟨356, true, (71457/500000)⟩, ⟨456, false, (403963/1000000)⟩, ⟨17, true, (50503/500000)⟩, ⟨26, true, (64289/500000)⟩, ⟨478, true, (138629/1000000)⟩, ⟨16, true, (100363/1000000)⟩, ⟨167, true, (162149/1000000)⟩, ⟨179, true, (122619/1000000)⟩, ⟨169, true, (49353/250000)⟩, ⟨679, true, (27617/250000)⟩, ⟨469, true, (384549/1000000)⟩, ⟨467, true, (38021/250000)⟩, ⟨146, true, (197707/1000000)⟩, ⟨456, true, (171847/1000000)⟩, ⟨357, true, (5513/40000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (873023/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨138, true, (163661/500000)⟩, ⟨258, true, (49363/125000)⟩, ⟨239, true, (336733/1000000)⟩, ⟨39, true, (377017/1000000)⟩, ⟨379, true, (67757/500000)⟩, ⟨568, true, (50237/250000)⟩, ⟨168, true, (56437/500000)⟩, ⟨578, true, (109713/1000000)⟩, ⟨346, true, (145739/1000000)⟩, ⟨268, true, (25239/250000)⟩, ⟨69, true, (191017/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (126977/1000000)⟩, ⟨248, true, (146847/1000000)⟩, ⟨139, true, (185753/500000)⟩, ⟨38, true, (38431/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 34, 36, 39, 40, 42, 43, 45, 46, 50, 52, 56, 59, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 57, 58, 30, 84, 38, 26], ⟨37, true, (18561/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 58, 59, 31, 71, 24, 38], ⟨137, true, (192157/500000)⟩⟩, ⟨.polynomial 50, [85, 82, 22], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 51, [85, 3, 62], ⟨56, true, (166471/500000)⟩⟩, ⟨.polynomial 52, [83, 78, 9], ⟨235, true, (164457/500000)⟩⟩, ⟨.polynomial 93, [84, 77, 7], ⟨237, true, (290207/1000000)⟩⟩, ⟨.polynomial 53, [82, 80, 24], ⟨245, true, (357847/1000000)⟩⟩, ⟨.polynomial 54, [83, 79, 23], ⟨247, true, (84521/250000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (84521/250000)⟩, ⟨245, true, (357847/1000000)⟩, ⟨237, true, (290207/1000000)⟩, ⟨235, true, (164457/500000)⟩, ⟨56, true, (166471/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (192157/500000)⟩, ⟨37, true, (18561/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [80, 40, 11], ⟨278, true, (330349/1000000)⟩⟩, ⟨.polynomial 83, [40, 78, 26], ⟨134, true, (218223/500000)⟩⟩, ⟨.polynomial 84, [11, 37, 72], ⟨349, true, (404063/1000000)⟩⟩, ⟨.polynomial 58, [30, 38, 69], ⟨359, true, (366339/1000000)⟩⟩, ⟨.polynomial 59, [81, 32, 41], ⟨138, true, (327777/1000000)⟩⟩, ⟨.polynomial 60, [82, 81, 26], ⟨139, true, (95853/250000)⟩⟩, ⟨.polynomial 61, [77, 76, 26], ⟨149, true, (308619/1000000)⟩⟩, ⟨.polynomial 62, [24, 77, 72], ⟨489, true, (324629/1000000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (324629/1000000)⟩, ⟨149, true, (308619/1000000)⟩, ⟨139, true, (95853/250000)⟩, ⟨138, true, (327777/1000000)⟩, ⟨359, true, (366339/1000000)⟩, ⟨349, true, (404063/1000000)⟩, ⟨134, true, (218223/500000)⟩, ⟨278, true, (330349/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [77, 75, 27], ⟨156, true, (348149/1000000)⟩⟩, ⟨.polynomial 85, [76, 75, 31], ⟨569, true, (74117/250000)⟩⟩, ⟨.polynomial 3, [96, 93, 43, 54, 66], ⟨234, true, (130069/1000000)⟩⟩, ⟨.polynomial 64, [54, 6, 90, 89, 59], ⟨358, true, (73621/500000)⟩⟩, ⟨.polynomial 86, [91, 6, 9, 7, 60], ⟨389, true, (58287/250000)⟩⟩, ⟨.polynomial 6, [91, 89, 9, 90, 66], ⟨356, true, (28583/200000)⟩⟩, ⟨.polynomial 65, [3, 87, 15, 93, 61], ⟨248, true, (2317/15625)⟩⟩, ⟨.polynomial 66, [15, 7, 0, 85, 73], ⟨478, true, (140969/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (140969/1000000)⟩, ⟨248, true, (2317/15625)⟩, ⟨356, true, (28583/200000)⟩, ⟨389, true, (58287/250000)⟩, ⟨358, true, (73621/500000)⟩, ⟨234, true, (130069/1000000)⟩, ⟨569, true, (74117/250000)⟩, ⟨156, true, (348149/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [14, 89, 95, 91, 63], ⟨148, true, (217439/1000000)⟩⟩, ⟨.polynomial 9, [109, 98, 107, 20, 80], ⟨357, true, (137871/1000000)⟩⟩, ⟨.polynomial 68, [96, 91, 6, 93, 68], ⟨345, true, (63667/500000)⟩⟩, ⟨.polynomial 10, [112, 12, 108, 104, 76], ⟨14, true, (65521/500000)⟩⟩, ⟨.polynomial 87, [104, 10, 102, 43, 34], ⟨269, true, (156783/1000000)⟩⟩, ⟨.polynomial 94, [23, 91, 21, 56, 76], ⟨279, true, (42073/250000)⟩⟩, ⟨.polynomial 17, [7, 63, 14, 38, 105, 110, 78], ⟨46, true, (30719/200000)⟩⟩, ⟨.polynomial 70, [91, 114, 17, 27, 19, 41, 52], ⟨69, true, (99121/500000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (99121/500000)⟩, ⟨46, true, (30719/200000)⟩, ⟨279, true, (42073/250000)⟩, ⟨269, true, (156783/1000000)⟩, ⟨14, true, (65521/500000)⟩, ⟨345, true, (63667/500000)⟩, ⟨357, true, (137871/1000000)⟩, ⟨148, true, (217439/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨69, true, (99121/500000)⟩, ⟨46, true, (30719/200000)⟩, ⟨279, true, (42073/250000)⟩, ⟨269, true, (156783/1000000)⟩, ⟨14, true, (65521/500000)⟩, ⟨345, true, (63667/500000)⟩, ⟨357, true, (137871/1000000)⟩, ⟨148, true, (217439/1000000)⟩, ⟨478, true, (140969/1000000)⟩, ⟨248, true, (2317/15625)⟩, ⟨356, true, (28583/200000)⟩, ⟨389, true, (58287/250000)⟩, ⟨358, true, (73621/500000)⟩, ⟨156, true, (348149/1000000)⟩, ⟨489, true, (324629/1000000)⟩, ⟨139, true, (95853/250000)⟩, ⟨138, true, (327777/1000000)⟩, ⟨278, true, (330349/1000000)⟩, ⟨247, true, (84521/250000)⟩, ⟨245, true, (357847/1000000)⟩, ⟨56, true, (166471/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (192157/500000)⟩, ⟨37, true, (18561/50000)⟩, ⟨347, true, (175549/1000000)⟩, ⟨468, true, (28121/200000)⟩, ⟨17, true, (50503/500000)⟩, ⟨26, true, (64289/500000)⟩, ⟨179, true, (122619/1000000)⟩, ⟨169, true, (49353/250000)⟩, ⟨469, true, (384549/1000000)⟩, ⟨146, true, (197707/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (873023/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨258, true, (49363/125000)⟩, ⟨379, true, (67757/500000)⟩, ⟨568, true, (50237/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 23, 24, 25, 28, 29, 30, 31, 33, 36, 39, 40, 44, 45, 47, 49, 52, 53, 54, 56, 59, 60, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [65, 79, 12, 76, 71, 74, 39], ⟨268, true, (101279/1000000)⟩⟩, ⟨.polynomial 23, [5, 7, 64, 85, 27, 6, 34], ⟨47, true, (27339/250000)⟩⟩, ⟨.polynomial 24, [11, 70, 16, 81, 77, 34, 50], ⟨346, true, (146719/1000000)⟩⟩, ⟨.polynomial 72, [76, 17, 20, 67, 38, 65, 53], ⟨578, true, (27853/250000)⟩⟩, ⟨.polynomial 88, [75, 32, 18, 26, 15, 67, 50], ⟨178, true, (193471/1000000)⟩⟩, ⟨.polynomial 26, [75, 85, 43, 37, 39, 42, 58], ⟨168, true, (56861/500000)⟩⟩, ⟨.polynomial 74, [11, 0, 73, 38, 76, 31, 46], ⟨568, true, (40519/200000)⟩⟩, ⟨.polynomial 89, [14, 75, 23, 37, 78, 36, 47], ⟨689, true, (57083/250000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (57083/250000)⟩, ⟨568, true, (40519/200000)⟩, ⟨168, true, (56861/500000)⟩, ⟨178, true, (193471/1000000)⟩, ⟨578, true, (27853/250000)⟩, ⟨346, true, (146719/1000000)⟩, ⟨47, true, (27339/250000)⟩, ⟨268, true, (101279/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [92, 36, 46, 44, 42, 66, 41], ⟨79, true, (31443/250000)⟩⟩, ⟨.polynomial 28, [79, 66, 25, 67, 21, 37, 51], ⟨379, true, (34081/250000)⟩⟩, ⟨.polynomial 29, [37, 11, 86], ⟨24, true, (375173/1000000)⟩⟩, ⟨.polynomial 77, [94, 11, 79], ⟨39, true, (192121/500000)⟩⟩, ⟨.polynomial 31, [10, 94, 78], ⟨45, true, (73839/250000)⟩⟩, ⟨.polynomial 90, [11, 4, 75], ⟨49, true, (5127/15625)⟩⟩, ⟨.polynomial 91, [93, 17, 82], ⟨239, true, (342783/1000000)⟩⟩, ⟨.polynomial 78, [89, 14, 8], ⟨258, true, (198437/500000)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (198437/500000)⟩, ⟨239, true, (342783/1000000)⟩, ⟨49, true, (5127/15625)⟩, ⟨45, true, (73839/250000)⟩, ⟨39, true, (192121/500000)⟩, ⟨24, true, (375173/1000000)⟩, ⟨379, true, (34081/250000)⟩, ⟨79, true, (31443/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [13, 85, 47], ⟨134, true, (218713/500000)⟩⟩, ⟨.polynomial 36, [23, 7, 75], ⟨359, true, (73439/200000)⟩⟩, ⟨.polynomial 38, [87, 50, 12], ⟨138, true, (2629/8000)⟩⟩, ⟨.polynomial 40, [27, 81, 76], ⟨489, true, (326969/1000000)⟩⟩, ⟨.polynomial 95, [38, 76], ⟨47, true, (2201/20000)⟩⟩, ⟨.polynomial 44, [4], ⟨145, false, (281287/500000)⟩⟩, ⟨.polynomial 45, [27], ⟨135, false, (436333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 99, 24, 50, 44, 101, 94], ⟨368, true, (24393/200000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (24393/200000)⟩, ⟨135, false, (436333/500000)⟩, ⟨145, false, (281287/500000)⟩, ⟨47, true, (2201/20000)⟩, ⟨489, true, (326969/1000000)⟩, ⟨138, true, (2629/8000)⟩, ⟨359, true, (73439/200000)⟩, ⟨134, true, (218713/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 23, 104, 51, 11, 43, 89], ⟨456, true, (172307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 24, 105, 52, 29, 102, 32], ⟨146, true, (7941/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 25, 106, 53, 5, 44, 34], ⟨467, true, (38577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 26, 107, 54, 13, 102, 7], ⟨469, true, (77433/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 27, 108, 55, 19, 30, 85], ⟨679, true, (111139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 39, 49, 112, 110, 44, 89], ⟨169, true, (203571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 36, 112, 53, 111, 45, 90], ⟨179, true, (24777/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 7, 111, 114, 57, 53, 26], ⟨167, true, (41219/250000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (41219/250000)⟩, ⟨179, true, (24777/200000)⟩, ⟨169, true, (203571/1000000)⟩, ⟨679, true, (111139/1000000)⟩, ⟨469, true, (77433/200000)⟩, ⟨467, true, (38577/250000)⟩, ⟨146, true, (7941/40000)⟩, ⟨456, true, (172307/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [83, 5, 104, 108, 117, 36, 58], ⟨16, true, (10043/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [83, 95, 35, 51, 18, 79], ⟨379, false, (37817/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [84, 96, 36, 52, 43, 14], ⟨478, true, (8867/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [75, 9, 104, 32, 121, 24, 120], ⟨26, true, (32349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [82, 98, 26, 60, 70, 40, 117], ⟨17, true, (50539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 50, 106, 47, 76, 15], ⟨456, false, (400261/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [83, 8, 106, 107, 108, 20], ⟨356, true, (14303/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [84, 9, 107, 108, 110, 46, 19], ⟨468, true, (141307/1000000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (141307/1000000)⟩, ⟨356, true, (14303/100000)⟩, ⟨456, false, (400261/1000000)⟩, ⟨17, true, (50539/500000)⟩, ⟨26, true, (32349/250000)⟩, ⟨478, true, (8867/62500)⟩, ⟨379, false, (37817/100000)⟩, ⟨16, true, (10043/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨468, true, (141307/1000000)⟩, ⟨356, true, (14303/100000)⟩, ⟨456, false, (400261/1000000)⟩, ⟨17, true, (50539/500000)⟩, ⟨26, true, (32349/250000)⟩, ⟨478, true, (8867/62500)⟩, ⟨379, false, (37817/100000)⟩, ⟨16, true, (10043/100000)⟩, ⟨167, true, (41219/250000)⟩, ⟨179, true, (24777/200000)⟩, ⟨169, true, (203571/1000000)⟩, ⟨679, true, (111139/1000000)⟩, ⟨469, true, (77433/200000)⟩, ⟨467, true, (38577/250000)⟩, ⟨146, true, (7941/40000)⟩, ⟨456, true, (172307/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (436333/500000)⟩, ⟨47, true, (2201/20000)⟩, ⟨138, true, (2629/8000)⟩, ⟨359, true, (73439/200000)⟩, ⟨134, true, (218713/500000)⟩, ⟨258, true, (198437/500000)⟩, ⟨239, true, (342783/1000000)⟩, ⟨39, true, (192121/500000)⟩, ⟨379, true, (34081/250000)⟩, ⟨689, true, (57083/250000)⟩, ⟨568, true, (40519/200000)⟩, ⟨168, true, (56861/500000)⟩, ⟨178, true, (193471/1000000)⟩, ⟨578, true, (27853/250000)⟩, ⟨346, true, (146719/1000000)⟩, ⟨268, true, (101279/1000000)⟩, ⟨69, true, (99121/500000)⟩, ⟨345, true, (63667/500000)⟩, ⟨248, true, (2317/15625)⟩, ⟨139, true, (95853/250000)⟩, ⟨56, true, (166471/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 28, 30, 32, 33, 34, 35, 36, 37, 39, 40, 45, 49, 55, 60, 61, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [47, 10, 70, 71, 17, 62], ⟨156, false, (624891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 10, 65, 66, 1, 29, 27], ⟨678, true, (138179/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 61, 66, 7, 33, 18, 72], ⟨367, true, (2087/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 64, 66, 37, 24, 34], ⟨347, true, (11023/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 33, 34, 67, 41, 11, 86], ⟨67, true, (74981/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 64, 65, 35, 91, 43, 29], ⟨37, true, (372889/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 65, 66, 36, 78, 25, 42], ⟨137, true, (193639/500000)⟩⟩, ⟨.polynomial 50, [92, 89, 23], ⟨38, true, (61593/200000)⟩⟩]
def state39 : List Endpoint := [⟨38, true, (61593/200000)⟩, ⟨137, true, (193639/500000)⟩, ⟨37, true, (372889/1000000)⟩, ⟨67, true, (74981/500000)⟩, ⟨347, true, (11023/62500)⟩, ⟨367, true, (2087/20000)⟩, ⟨678, true, (138179/1000000)⟩, ⟨156, false, (624891/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 96, [26, 92, 76], ⟨45, true, (5921/20000)⟩⟩, ⟨.polynomial 51, [93, 4, 70], ⟨56, true, (167981/500000)⟩⟩, ⟨.polynomial 52, [91, 86, 11], ⟨235, true, (32903/100000)⟩⟩, ⟨.polynomial 93, [92, 85, 8], ⟨237, true, (5807/20000)⟩⟩, ⟨.polynomial 53, [90, 88, 27], ⟨245, true, (358307/1000000)⟩⟩, ⟨.polynomial 54, [91, 87, 26], ⟨247, true, (85077/250000)⟩⟩, ⟨.polynomial 57, [88, 46, 12], ⟨278, true, (166229/500000)⟩⟩, ⟨.polynomial 83, [46, 86, 29], ⟨134, true, (109561/250000)⟩⟩]
def state40 : List Endpoint := [⟨134, true, (109561/250000)⟩, ⟨278, true, (166229/500000)⟩, ⟨247, true, (85077/250000)⟩, ⟨245, true, (358307/1000000)⟩, ⟨237, true, (5807/20000)⟩, ⟨235, true, (32903/100000)⟩, ⟨56, true, (167981/500000)⟩, ⟨45, true, (5921/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 84, [12, 41, 80], ⟨349, true, (101423/250000)⟩⟩, ⟨.polynomial 59, [88, 33, 45], ⟨138, true, (328687/1000000)⟩⟩, ⟨.polynomial 60, [89, 88, 28], ⟨139, true, (389571/1000000)⟩⟩, ⟨.polynomial 61, [84, 83, 28], ⟨149, true, (61977/200000)⟩⟩, ⟨.polynomial 62, [25, 84, 79], ⟨489, true, (5123/15625)⟩⟩, ⟨.polynomial 63, [84, 82, 29], ⟨156, true, (87719/250000)⟩⟩, ⟨.polynomial 85, [83, 82, 33], ⟨569, true, (297139/1000000)⟩⟩, ⟨.polynomial 3, [103, 100, 46, 58, 73], ⟨234, true, (131647/1000000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (131647/1000000)⟩, ⟨569, true, (297139/1000000)⟩, ⟨156, true, (87719/250000)⟩, ⟨489, true, (5123/15625)⟩, ⟨149, true, (61977/200000)⟩, ⟨139, true, (389571/1000000)⟩, ⟨138, true, (328687/1000000)⟩, ⟨349, true, (101423/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [58, 6, 97, 96, 66], ⟨358, true, (29513/200000)⟩⟩, ⟨.polynomial 86, [98, 6, 8, 7, 67], ⟨389, true, (47039/200000)⟩⟩, ⟨.polynomial 65, [2, 93, 13, 99, 67], ⟨248, true, (148907/1000000)⟩⟩, ⟨.polynomial 66, [13, 6, 0, 91, 79], ⟨478, true, (71559/500000)⟩⟩, ⟨.polynomial 67, [12, 95, 101, 97, 69], ⟨148, true, (43597/200000)⟩⟩, ⟨.polynomial 9, [115, 104, 113, 18, 86], ⟨357, true, (68943/500000)⟩⟩, ⟨.polynomial 68, [102, 97, 5, 99, 74], ⟨345, true, (63721/500000)⟩⟩, ⟨.polynomial 10, [118, 11, 114, 110, 82], ⟨14, true, (32817/250000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (32817/250000)⟩, ⟨345, true, (63721/500000)⟩, ⟨357, true, (68943/500000)⟩, ⟨148, true, (43597/200000)⟩, ⟨478, true, (71559/500000)⟩, ⟨248, true, (148907/1000000)⟩, ⟨389, true, (47039/200000)⟩, ⟨358, true, (29513/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [110, 9, 108, 44, 34], ⟨269, true, (39749/250000)⟩⟩, ⟨.polynomial 94, [21, 97, 19, 58, 82], ⟨279, true, (169657/1000000)⟩⟩, ⟨.polynomial 17, [7, 67, 13, 38, 111, 116, 84], ⟨46, true, (155739/1000000)⟩⟩, ⟨.polynomial 70, [97, 120, 16, 25, 55, 42, 52], ⟨69, true, (202147/1000000)⟩⟩, ⟨.polynomial 71, [103, 117, 11, 114, 109, 112, 77], ⟨268, true, (101377/1000000)⟩⟩, ⟨.polynomial 24, [10, 107, 16, 118, 114, 53, 87], ⟨346, true, (73589/500000)⟩⟩, ⟨.polynomial 72, [113, 17, 23, 104, 60, 102, 90], ⟨578, true, (112189/1000000)⟩⟩, ⟨.polynomial 88, [112, 48, 18, 32, 13, 104, 87], ⟨178, true, (196567/1000000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (196567/1000000)⟩, ⟨578, true, (112189/1000000)⟩, ⟨346, true, (73589/500000)⟩, ⟨268, true, (101377/1000000)⟩, ⟨69, true, (202147/1000000)⟩, ⟨46, true, (155739/1000000)⟩, ⟨279, true, (169657/1000000)⟩, ⟨269, true, (39749/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨178, true, (196567/1000000)⟩, ⟨578, true, (112189/1000000)⟩, ⟨346, true, (73589/500000)⟩, ⟨268, true, (101377/1000000)⟩, ⟨69, true, (202147/1000000)⟩, ⟨46, true, (155739/1000000)⟩, ⟨279, true, (169657/1000000)⟩, ⟨269, true, (39749/250000)⟩, ⟨14, true, (32817/250000)⟩, ⟨345, true, (63721/500000)⟩, ⟨357, true, (68943/500000)⟩, ⟨148, true, (43597/200000)⟩, ⟨478, true, (71559/500000)⟩, ⟨248, true, (148907/1000000)⟩, ⟨358, true, (29513/200000)⟩, ⟨156, true, (87719/250000)⟩, ⟨139, true, (389571/1000000)⟩, ⟨138, true, (328687/1000000)⟩, ⟨134, true, (109561/250000)⟩, ⟨247, true, (85077/250000)⟩, ⟨245, true, (358307/1000000)⟩, ⟨56, true, (167981/500000)⟩, ⟨45, true, (5921/20000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (193639/500000)⟩, ⟨37, true, (372889/1000000)⟩, ⟨347, true, (11023/62500)⟩, ⟨468, true, (141307/1000000)⟩, ⟨356, true, (14303/100000)⟩, ⟨17, true, (50539/500000)⟩, ⟨26, true, (32349/250000)⟩, ⟨379, false, (37817/100000)⟩, ⟨179, true, (24777/200000)⟩, ⟨169, true, (203571/1000000)⟩, ⟨469, true, (77433/200000)⟩, ⟨146, true, (7941/40000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (436333/500000)⟩, ⟨47, true, (2201/20000)⟩, ⟨379, true, (34081/250000)⟩, ⟨568, true, (40519/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 22, 24, 26, 27, 30, 31, 32, 33, 34, 36, 40, 41, 43, 44, 46, 49, 50, 52, 54, 56, 57, 58, 65, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 26, [74, 84, 42, 36, 41, 40, 57], ⟨168, true, (113933/1000000)⟩⟩, ⟨.polynomial 74, [10, 0, 72, 37, 75, 28, 45], ⟨568, true, (203349/1000000)⟩⟩, ⟨.polynomial 89, [13, 74, 19, 36, 77, 35, 46], ⟨689, true, (115437/500000)⟩⟩, ⟨.polynomial 75, [91, 35, 45, 42, 44, 65, 40], ⟨79, true, (126931/1000000)⟩⟩, ⟨.polynomial 97, [22, 65, 21, 70, 79, 36, 35], ⟨148, true, (21907/100000)⟩⟩, ⟨.polynomial 28, [79, 66, 22, 67, 19, 37, 51], ⟨379, true, (136699/1000000)⟩⟩, ⟨.polynomial 29, [36, 11, 86], ⟨24, true, (75627/200000)⟩⟩, ⟨.polynomial 77, [94, 11, 79], ⟨39, true, (388147/1000000)⟩⟩]
def state44 : List Endpoint := [⟨39, true, (388147/1000000)⟩, ⟨24, true, (75627/200000)⟩, ⟨379, true, (136699/1000000)⟩, ⟨148, true, (21907/100000)⟩, ⟨79, true, (126931/1000000)⟩, ⟨689, true, (115437/500000)⟩, ⟨568, true, (203349/1000000)⟩, ⟨168, true, (113933/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [46, 4, 74], ⟨49, true, (329981/1000000)⟩⟩, ⟨.polynomial 91, [92, 16, 81], ⟨239, true, (86249/250000)⟩⟩, ⟨.polynomial 78, [88, 13, 8], ⟨258, true, (198863/500000)⟩⟩, ⟨.polynomial 92, [13, 84, 46], ⟨134, true, (438703/1000000)⟩⟩, ⟨.polynomial 36, [22, 6, 74], ⟨359, true, (73517/200000)⟩⟩, ⟨.polynomial 38, [86, 49, 12], ⟨138, true, (164449/500000)⟩⟩, ⟨.polynomial 40, [26, 80, 75], ⟨489, true, (164559/500000)⟩⟩, ⟨.polynomial 95, [34, 75], ⟨47, true, (55387/500000)⟩⟩]
def state45 : List Endpoint := [⟨47, true, (55387/500000)⟩, ⟨489, true, (164559/500000)⟩, ⟨138, true, (164449/500000)⟩, ⟨359, true, (73517/200000)⟩, ⟨134, true, (438703/1000000)⟩, ⟨258, true, (198863/500000)⟩, ⟨239, true, (86249/250000)⟩, ⟨49, true, (329981/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [4], ⟨145, false, (561297/1000000)⟩⟩, ⟨.polynomial 45, [26], ⟨135, false, (436279/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 98, 23, 48, 41, 100, 93], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 22, 103, 49, 41, 39, 88], ⟨456, true, (8627/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 23, 104, 50, 28, 101, 15], ⟨146, true, (99579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 24, 105, 51, 5, 40, 33], ⟨467, true, (31129/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [80, 25, 106, 52, 13, 101, 7], ⟨469, true, (38891/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [81, 26, 107, 53, 19, 29, 84], ⟨679, true, (55787/500000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (55787/500000)⟩, ⟨469, true, (38891/100000)⟩, ⟨467, true, (31129/200000)⟩, ⟨146, true, (99579/500000)⟩, ⟨456, true, (8627/50000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (436279/500000)⟩, ⟨145, false, (561297/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 52, 45, 111, 109, 40, 88], ⟨169, true, (10347/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 35, 111, 50, 110, 41, 89], ⟨179, true, (6227/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [82, 7, 110, 113, 55, 50, 26], ⟨167, true, (82977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [82, 5, 103, 107, 116, 35, 56], ⟨16, true, (50239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [82, 94, 34, 47, 18, 78], ⟨379, false, (75173/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [83, 95, 35, 48, 42, 14], ⟨478, true, (71801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [74, 9, 103, 32, 120, 23, 119], ⟨26, true, (64889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [81, 97, 25, 57, 72, 39, 116], ⟨17, true, (50567/500000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (50567/500000)⟩, ⟨26, true, (64889/500000)⟩, ⟨478, true, (71801/500000)⟩, ⟨379, false, (75173/200000)⟩, ⟨16, true, (50239/500000)⟩, ⟨167, true, (82977/500000)⟩, ⟨179, true, (6227/50000)⟩, ⟨169, true, (10347/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨17, true, (50567/500000)⟩, ⟨26, true, (64889/500000)⟩, ⟨478, true, (71801/500000)⟩, ⟨379, false, (75173/200000)⟩, ⟨16, true, (50239/500000)⟩, ⟨167, true, (82977/500000)⟩, ⟨179, true, (6227/50000)⟩, ⟨169, true, (10347/50000)⟩, ⟨679, true, (55787/500000)⟩, ⟨469, true, (38891/100000)⟩, ⟨467, true, (31129/200000)⟩, ⟨146, true, (99579/500000)⟩, ⟨456, true, (8627/50000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (436279/500000)⟩, ⟨145, false, (561297/1000000)⟩, ⟨47, true, (55387/500000)⟩, ⟨489, true, (164559/500000)⟩, ⟨138, true, (164449/500000)⟩, ⟨359, true, (73517/200000)⟩, ⟨134, true, (438703/1000000)⟩, ⟨258, true, (198863/500000)⟩, ⟨239, true, (86249/250000)⟩, ⟨39, true, (388147/1000000)⟩, ⟨379, true, (136699/1000000)⟩, ⟨148, true, (21907/100000)⟩, ⟨689, true, (115437/500000)⟩, ⟨568, true, (203349/1000000)⟩, ⟨168, true, (113933/1000000)⟩, ⟨178, true, (196567/1000000)⟩, ⟨578, true, (112189/1000000)⟩, ⟨346, true, (73589/500000)⟩, ⟨268, true, (101377/1000000)⟩, ⟨69, true, (202147/1000000)⟩, ⟨345, true, (63721/500000)⟩, ⟨248, true, (148907/1000000)⟩, ⟨156, true, (87719/250000)⟩, ⟨139, true, (389571/1000000)⟩, ⟨56, true, (167981/500000)⟩, ⟨38, true, (61593/200000)⟩, ⟨356, true, (14303/100000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 41, 45, 47, 48, 53, 55, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 36, 73, 40, 43, 15], ⟨456, false, (99703/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 8, 73, 74, 75, 20], ⟨356, true, (143083/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 9, 74, 75, 77, 27, 19], ⟨468, true, (17727/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [52, 10, 75, 76, 17, 67], ⟨156, false, (156203/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 10, 70, 71, 1, 32, 30], ⟨678, true, (138863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [52, 66, 71, 7, 36, 18, 77], ⟨367, true, (52207/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 69, 71, 40, 26, 37], ⟨347, true, (176709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 36, 37, 72, 45, 11, 91], ⟨67, true, (75793/500000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (75793/500000)⟩, ⟨347, true, (176709/1000000)⟩, ⟨367, true, (52207/500000)⟩, ⟨678, true, (138863/1000000)⟩, ⟨156, false, (156203/250000)⟩, ⟨468, true, (17727/125000)⟩, ⟨356, true, (143083/1000000)⟩, ⟨456, false, (99703/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 69, 70, 38, 96, 47, 31], ⟨37, true, (373661/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [54, 70, 71, 39, 83, 27, 46], ⟨137, true, (194271/500000)⟩⟩, ⟨.polynomial 50, [97, 94, 23], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 96, [27, 97, 81], ⟨45, true, (148387/500000)⟩⟩, ⟨.polynomial 51, [98, 4, 75], ⟨56, true, (168793/500000)⟩⟩, ⟨.polynomial 52, [96, 91, 11], ⟨235, true, (329083/1000000)⟩⟩, ⟨.polynomial 93, [97, 90, 8], ⟨237, true, (145207/500000)⟩⟩, ⟨.polynomial 53, [95, 93, 27], ⟨245, true, (17927/50000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (17927/50000)⟩, ⟨237, true, (145207/500000)⟩, ⟨235, true, (329083/1000000)⟩, ⟨56, true, (168793/500000)⟩, ⟨45, true, (148387/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (194271/500000)⟩, ⟨37, true, (373661/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [96, 92, 26], ⟨247, true, (68329/200000)⟩⟩, ⟨.polynomial 57, [93, 49, 12], ⟨278, true, (8331/25000)⟩⟩, ⟨.polynomial 83, [49, 91, 29], ⟨134, true, (54917/125000)⟩⟩, ⟨.polynomial 84, [12, 43, 85], ⟨349, true, (50801/125000)⟩⟩, ⟨.polynomial 59, [93, 33, 48], ⟨138, true, (164453/500000)⟩⟩, ⟨.polynomial 60, [94, 93, 28], ⟨139, true, (19647/50000)⟩⟩, ⟨.polynomial 61, [89, 88, 28], ⟨149, true, (15527/50000)⟩⟩, ⟨.polynomial 62, [25, 89, 84], ⟨489, true, (164801/500000)⟩⟩]
def state50 : List Endpoint := [⟨489, true, (164801/500000)⟩, ⟨149, true, (15527/50000)⟩, ⟨139, true, (19647/50000)⟩, ⟨138, true, (164453/500000)⟩, ⟨349, true, (50801/125000)⟩, ⟨134, true, (54917/125000)⟩, ⟨278, true, (8331/25000)⟩, ⟨247, true, (68329/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 63, [89, 87, 29], ⟨156, true, (175977/500000)⟩⟩, ⟨.polynomial 85, [88, 87, 33], ⟨569, true, (148787/500000)⟩⟩, ⟨.polynomial 3, [108, 105, 48, 61, 78], ⟨234, true, (26453/200000)⟩⟩, ⟨.polynomial 64, [61, 6, 102, 101, 71], ⟨358, true, (147653/1000000)⟩⟩, ⟨.polynomial 86, [103, 6, 8, 7, 72], ⟨389, true, (236079/1000000)⟩⟩, ⟨.polynomial 65, [2, 98, 13, 104, 72], ⟨248, true, (74583/500000)⟩⟩, ⟨.polynomial 66, [13, 6, 0, 96, 84], ⟨478, true, (451/3125)⟩⟩, ⟨.polynomial 9, [119, 108, 117, 17, 90], ⟨357, true, (137893/1000000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (137893/1000000)⟩, ⟨478, true, (451/3125)⟩, ⟨248, true, (74583/500000)⟩, ⟨389, true, (236079/1000000)⟩, ⟨358, true, (147653/1000000)⟩, ⟨234, true, (26453/200000)⟩, ⟨569, true, (148787/500000)⟩, ⟨156, true, (175977/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [106, 101, 4, 103, 78], ⟨345, true, (7967/62500)⟩⟩, ⟨.polynomial 10, [122, 10, 118, 114, 86], ⟨14, true, (65693/500000)⟩⟩, ⟨.polynomial 87, [114, 8, 112, 43, 33], ⟨269, true, (80041/500000)⟩⟩, ⟨.polynomial 94, [20, 101, 18, 59, 86], ⟨279, true, (42597/250000)⟩⟩, ⟨.polynomial 17, [6, 69, 12, 37, 115, 120, 88], ⟨46, true, (78431/500000)⟩⟩, ⟨.polynomial 70, [101, 124, 15, 24, 56, 41, 51], ⟨69, true, (102133/500000)⟩⟩, ⟨.polynomial 71, [107, 121, 10, 118, 113, 116, 81], ⟨268, true, (25351/250000)⟩⟩, ⟨.polynomial 24, [9, 111, 15, 122, 118, 52, 91], ⟨346, true, (36849/250000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (36849/250000)⟩, ⟨268, true, (25351/250000)⟩, ⟨69, true, (102133/500000)⟩, ⟨46, true, (78431/500000)⟩, ⟨279, true, (42597/250000)⟩, ⟨269, true, (80041/500000)⟩, ⟨14, true, (65693/500000)⟩, ⟨345, true, (7967/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨346, true, (36849/250000)⟩, ⟨268, true, (25351/250000)⟩, ⟨69, true, (102133/500000)⟩, ⟨46, true, (78431/500000)⟩, ⟨279, true, (42597/250000)⟩, ⟨269, true, (80041/500000)⟩, ⟨14, true, (65693/500000)⟩, ⟨345, true, (7967/62500)⟩, ⟨357, true, (137893/1000000)⟩, ⟨478, true, (451/3125)⟩, ⟨248, true, (74583/500000)⟩, ⟨389, true, (236079/1000000)⟩, ⟨358, true, (147653/1000000)⟩, ⟨156, true, (175977/500000)⟩, ⟨489, true, (164801/500000)⟩, ⟨139, true, (19647/50000)⟩, ⟨138, true, (164453/500000)⟩, ⟨134, true, (54917/125000)⟩, ⟨278, true, (8331/25000)⟩, ⟨247, true, (68329/200000)⟩, ⟨245, true, (17927/50000)⟩, ⟨56, true, (168793/500000)⟩, ⟨45, true, (148387/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (194271/500000)⟩, ⟨37, true, (373661/1000000)⟩, ⟨347, true, (176709/1000000)⟩, ⟨468, true, (17727/125000)⟩, ⟨356, true, (143083/1000000)⟩, ⟨17, true, (50567/500000)⟩, ⟨26, true, (64889/500000)⟩, ⟨379, false, (75173/200000)⟩, ⟨179, true, (6227/50000)⟩, ⟨169, true, (10347/50000)⟩, ⟨469, true, (38891/100000)⟩, ⟨146, true, (99579/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (436279/500000)⟩, ⟨47, true, (55387/500000)⟩, ⟨258, true, (198863/500000)⟩, ⟨379, true, (136699/1000000)⟩, ⟨148, true, (21907/100000)⟩, ⟨568, true, (203349/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 37, 38, 40, 41, 43, 46, 47, 49, 51, 53, 54, 56, 61, 64, 65, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 72, [79, 14, 18, 70, 39, 68, 56], ⟨578, true, (56273/500000)⟩⟩, ⟨.polynomial 88, [78, 33, 15, 25, 12, 70, 53], ⟨178, true, (99037/500000)⟩⟩, ⟨.polynomial 26, [78, 88, 46, 38, 45, 44, 61], ⟨168, true, (114027/1000000)⟩⟩, ⟨.polynomial 74, [10, 0, 76, 39, 79, 30, 49], ⟨568, true, (25483/125000)⟩⟩, ⟨.polynomial 89, [45, 78, 20, 38, 81, 37, 50], ⟨689, true, (232363/1000000)⟩⟩, ⟨.polynomial 75, [95, 37, 49, 45, 48, 69, 42], ⟨79, true, (63757/500000)⟩⟩, ⟨.polynomial 97, [23, 69, 22, 74, 83, 38, 37], ⟨148, true, (2209/10000)⟩⟩, ⟨.polynomial 28, [83, 70, 23, 71, 19, 39, 55], ⟨379, true, (136853/1000000)⟩⟩]
def state53 : List Endpoint := [⟨379, true, (136853/1000000)⟩, ⟨148, true, (2209/10000)⟩, ⟨79, true, (63757/500000)⟩, ⟨689, true, (232363/1000000)⟩, ⟨568, true, (25483/125000)⟩, ⟨168, true, (114027/1000000)⟩, ⟨178, true, (99037/500000)⟩, ⟨578, true, (56273/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 29, [38, 11, 90], ⟨24, true, (9491/25000)⟩⟩, ⟨.polynomial 77, [98, 11, 83], ⟨39, true, (195133/500000)⟩⟩, ⟨.polynomial 90, [48, 4, 78], ⟨49, true, (41411/125000)⟩⟩, ⟨.polynomial 91, [96, 16, 85], ⟨239, true, (173041/500000)⟩⟩, ⟨.polynomial 78, [92, 13, 8], ⟨258, true, (99567/250000)⟩⟩, ⟨.polynomial 92, [13, 88, 48], ⟨134, true, (219777/500000)⟩⟩, ⟨.polynomial 36, [22, 6, 78], ⟨359, true, (183873/500000)⟩⟩, ⟨.polynomial 38, [90, 51, 12], ⟨138, true, (329/1000)⟩⟩]
def state54 : List Endpoint := [⟨138, true, (329/1000)⟩, ⟨359, true, (183873/500000)⟩, ⟨134, true, (219777/500000)⟩, ⟨258, true, (99567/250000)⟩, ⟨239, true, (173041/500000)⟩, ⟨49, true, (41411/125000)⟩, ⟨39, true, (195133/500000)⟩, ⟨24, true, (9491/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [25, 84, 79], ⟨489, true, (4129/12500)⟩⟩, ⟨.polynomial 95, [36, 79], ⟨47, true, (111209/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨145, false, (280223/500000)⟩⟩, ⟨.polynomial 45, [26], ⟨135, false, (54533/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 102, 23, 50, 43, 104, 97], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 22, 107, 51, 43, 41, 92], ⟨456, true, (172717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 23, 108, 52, 28, 105, 15], ⟨146, true, (99853/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 24, 109, 53, 5, 42, 32], ⟨467, true, (6257/40000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (6257/40000)⟩, ⟨146, true, (99853/500000)⟩, ⟨456, true, (172717/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (54533/62500)⟩, ⟨145, false, (280223/500000)⟩, ⟨47, true, (111209/1000000)⟩, ⟨489, true, (4129/12500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 25, 110, 54, 13, 105, 7], ⟨469, true, (194967/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 26, 111, 55, 19, 29, 88], ⟨679, true, (111799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 54, 47, 115, 113, 41, 92], ⟨169, true, (26099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 35, 115, 52, 114, 42, 93], ⟨179, true, (124899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 7, 114, 117, 57, 52, 26], ⟨167, true, (83231/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [86, 5, 107, 111, 120, 35, 58], ⟨16, true, (50253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [86, 98, 34, 49, 18, 82], ⟨379, false, (74901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [87, 99, 35, 50, 41, 14], ⟨478, true, (723/5000)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (723/5000)⟩, ⟨379, false, (74901/200000)⟩, ⟨16, true, (50253/500000)⟩, ⟨167, true, (83231/500000)⟩, ⟨179, true, (124899/1000000)⟩, ⟨169, true, (26099/125000)⟩, ⟨679, true, (111799/1000000)⟩, ⟨469, true, (194967/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨478, true, (723/5000)⟩, ⟨379, false, (74901/200000)⟩, ⟨16, true, (50253/500000)⟩, ⟨167, true, (83231/500000)⟩, ⟨179, true, (124899/1000000)⟩, ⟨169, true, (26099/125000)⟩, ⟨679, true, (111799/1000000)⟩, ⟨469, true, (194967/500000)⟩, ⟨467, true, (6257/40000)⟩, ⟨146, true, (99853/500000)⟩, ⟨456, true, (172717/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (54533/62500)⟩, ⟨145, false, (280223/500000)⟩, ⟨47, true, (111209/1000000)⟩, ⟨489, true, (4129/12500)⟩, ⟨138, true, (329/1000)⟩, ⟨359, true, (183873/500000)⟩, ⟨134, true, (219777/500000)⟩, ⟨258, true, (99567/250000)⟩, ⟨239, true, (173041/500000)⟩, ⟨39, true, (195133/500000)⟩, ⟨24, true, (9491/25000)⟩, ⟨379, true, (136853/1000000)⟩, ⟨148, true, (2209/10000)⟩, ⟨689, true, (232363/1000000)⟩, ⟨568, true, (25483/125000)⟩, ⟨168, true, (114027/1000000)⟩, ⟨178, true, (99037/500000)⟩, ⟨578, true, (56273/500000)⟩, ⟨346, true, (36849/250000)⟩, ⟨268, true, (25351/250000)⟩, ⟨69, true, (102133/500000)⟩, ⟨14, true, (65693/500000)⟩, ⟨345, true, (7967/62500)⟩, ⟨248, true, (74583/500000)⟩, ⟨156, true, (175977/500000)⟩, ⟨139, true, (19647/50000)⟩, ⟨56, true, (168793/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨347, true, (176709/1000000)⟩, ⟨356, true, (143083/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 42, 45, 47, 53, 55, 58, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 9, 74, 30, 91, 22, 90], ⟨26, true, (32493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [52, 68, 24, 41, 43, 34, 87], ⟨17, true, (101161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 38, 76, 43, 46, 15], ⟨456, false, (199037/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 8, 76, 77, 78, 20], ⟨356, true, (2236/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [54, 9, 77, 78, 80, 28, 19], ⟨468, true, (5689/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [55, 10, 78, 79, 17, 70], ⟨156, false, (624791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 10, 73, 74, 1, 33, 31], ⟨678, true, (34817/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [55, 69, 74, 7, 37, 18, 80], ⟨367, true, (26111/250000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (26111/250000)⟩, ⟨678, true, (34817/250000)⟩, ⟨156, false, (624791/1000000)⟩, ⟨468, true, (5689/40000)⟩, ⟨356, true, (2236/15625)⟩, ⟨456, false, (199037/500000)⟩, ⟨17, true, (101161/1000000)⟩, ⟨26, true, (32493/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 72, 74, 42, 26, 38], ⟨347, true, (176891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [56, 37, 38, 75, 47, 11, 94], ⟨67, true, (152423/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 72, 73, 39, 99, 49, 31], ⟨37, true, (374057/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 73, 74, 40, 86, 27, 48], ⟨137, true, (973/2500)⟩⟩, ⟨.polynomial 50, [100, 97, 23], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 96, [27, 100, 84], ⟨45, true, (297209/1000000)⟩⟩, ⟨.polynomial 51, [101, 4, 78], ⟨56, true, (338423/1000000)⟩⟩, ⟨.polynomial 52, [99, 94, 11], ⟨235, true, (20569/62500)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (20569/62500)⟩, ⟨56, true, (338423/1000000)⟩, ⟨45, true, (297209/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (973/2500)⟩, ⟨37, true, (374057/1000000)⟩, ⟨67, true, (152423/1000000)⟩, ⟨347, true, (176891/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 93, [100, 93, 8], ⟨237, true, (72611/250000)⟩⟩, ⟨.polynomial 53, [98, 96, 27], ⟨245, true, (358717/1000000)⟩⟩, ⟨.polynomial 54, [99, 95, 26], ⟨247, true, (13697/40000)⟩⟩, ⟨.polynomial 57, [96, 50, 12], ⟨278, true, (41709/125000)⟩⟩, ⟨.polynomial 83, [50, 94, 29], ⟨134, true, (220051/500000)⟩⟩, ⟨.polynomial 84, [12, 44, 88], ⟨349, true, (50843/125000)⟩⟩, ⟨.polynomial 59, [96, 33, 49], ⟨138, true, (329001/1000000)⟩⟩, ⟨.polynomial 60, [97, 96, 28], ⟨139, true, (49349/125000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (49349/125000)⟩, ⟨138, true, (329001/1000000)⟩, ⟨349, true, (50843/125000)⟩, ⟨134, true, (220051/500000)⟩, ⟨278, true, (41709/125000)⟩, ⟨247, true, (13697/40000)⟩, ⟨245, true, (358717/1000000)⟩, ⟨237, true, (72611/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [92, 91, 28], ⟨149, true, (310899/1000000)⟩⟩, ⟨.polynomial 62, [25, 92, 87], ⟨489, true, (1653/5000)⟩⟩, ⟨.polynomial 63, [92, 90, 29], ⟨156, true, (176231/500000)⟩⟩, ⟨.polynomial 85, [91, 90, 33], ⟨569, true, (297799/1000000)⟩⟩, ⟨.polynomial 3, [111, 108, 48, 63, 81], ⟨234, true, (16569/125000)⟩⟩, ⟨.polynomial 64, [63, 6, 105, 104, 74], ⟨358, true, (36921/250000)⟩⟩, ⟨.polynomial 86, [106, 6, 8, 7, 75], ⟨389, true, (9461/40000)⟩⟩, ⟨.polynomial 65, [2, 101, 13, 107, 75], ⟨248, true, (149307/1000000)⟩⟩]
def state60 : List Endpoint := [⟨248, true, (149307/1000000)⟩, ⟨389, true, (9461/40000)⟩, ⟨358, true, (36921/250000)⟩, ⟨234, true, (16569/125000)⟩, ⟨569, true, (297799/1000000)⟩, ⟨156, true, (176231/500000)⟩, ⟨489, true, (1653/5000)⟩, ⟨149, true, (310899/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨248, true, (149307/1000000)⟩, ⟨389, true, (9461/40000)⟩, ⟨358, true, (36921/250000)⟩, ⟨569, true, (297799/1000000)⟩, ⟨156, true, (176231/500000)⟩, ⟨489, true, (1653/5000)⟩, ⟨149, true, (310899/1000000)⟩, ⟨139, true, (49349/125000)⟩, ⟨138, true, (329001/1000000)⟩, ⟨134, true, (220051/500000)⟩, ⟨278, true, (41709/125000)⟩, ⟨247, true, (13697/40000)⟩, ⟨245, true, (358717/1000000)⟩, ⟨237, true, (72611/250000)⟩, ⟨235, true, (20569/62500)⟩, ⟨56, true, (338423/1000000)⟩, ⟨45, true, (297209/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (973/2500)⟩, ⟨37, true, (374057/1000000)⟩, ⟨347, true, (176891/1000000)⟩, ⟨468, true, (5689/40000)⟩, ⟨356, true, (2236/15625)⟩, ⟨456, false, (199037/500000)⟩, ⟨17, true, (101161/1000000)⟩, ⟨26, true, (32493/250000)⟩, ⟨379, false, (74901/200000)⟩, ⟨16, true, (50253/500000)⟩, ⟨179, true, (124899/1000000)⟩, ⟨169, true, (26099/125000)⟩, ⟨469, true, (194967/500000)⟩, ⟨146, true, (99853/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (54533/62500)⟩, ⟨47, true, (111209/1000000)⟩, ⟨359, true, (183873/500000)⟩, ⟨258, true, (99567/250000)⟩, ⟨379, true, (136853/1000000)⟩, ⟨148, true, (2209/10000)⟩, ⟨568, true, (25483/125000)⟩, ⟨69, true, (102133/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨247, false, (288157562307/500000000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 41, 43, 44, 46, 49, 51, 55, 56, 58, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [11, 5, 0, 66, 54], ⟨478, true, (72509/500000)⟩⟩, ⟨.polynomial 9, [89, 78, 87, 15, 60], ⟨357, true, (17237/125000)⟩⟩, ⟨.polynomial 68, [76, 71, 4, 73, 48], ⟨345, true, (63741/500000)⟩⟩, ⟨.polynomial 10, [92, 9, 88, 84, 56], ⟨14, true, (2629/20000)⟩⟩, ⟨.polynomial 87, [84, 7, 82, 34, 27], ⟨269, true, (160671/1000000)⟩⟩, ⟨.polynomial 94, [18, 71, 16, 42, 56], ⟨279, true, (170763/1000000)⟩⟩, ⟨.polynomial 17, [6, 46, 11, 31, 85, 90, 58], ⟨46, true, (39369/250000)⟩⟩, ⟨.polynomial 70, [71, 94, 14, 22, 42, 34, 40], ⟨69, true, (102699/500000)⟩⟩]
def state61 : List Endpoint := [⟨69, true, (102699/500000)⟩, ⟨46, true, (39369/250000)⟩, ⟨279, true, (170763/1000000)⟩, ⟨269, true, (160671/1000000)⟩, ⟨14, true, (2629/20000)⟩, ⟨345, true, (63741/500000)⟩, ⟨357, true, (17237/125000)⟩, ⟨478, true, (72509/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 71, [77, 91, 10, 88, 83, 86, 51], ⟨268, true, (101413/1000000)⟩⟩, ⟨.polynomial 24, [9, 81, 14, 92, 88, 41, 61], ⟨346, true, (147517/1000000)⟩⟩, ⟨.polynomial 72, [87, 15, 20, 78, 46, 76, 64], ⟨578, true, (22551/200000)⟩⟩, ⟨.polynomial 88, [86, 39, 16, 29, 12, 78, 61], ⟨178, true, (49727/250000)⟩⟩, ⟨.polynomial 26, [86, 96, 54, 44, 53, 51, 69], ⟨168, true, (114091/1000000)⟩⟩, ⟨.polynomial 74, [10, 0, 84, 45, 87, 34, 57], ⟨568, true, (204271/1000000)⟩⟩, ⟨.polynomial 89, [52, 86, 22, 44, 89, 43, 58], ⟨689, true, (58339/250000)⟩⟩, ⟨.polynomial 75, [103, 43, 57, 52, 56, 77, 48], ⟨79, true, (127823/1000000)⟩⟩]
def state62 : List Endpoint := [⟨79, true, (127823/1000000)⟩, ⟨689, true, (58339/250000)⟩, ⟨568, true, (204271/1000000)⟩, ⟨168, true, (114091/1000000)⟩, ⟨178, true, (49727/250000)⟩, ⟨578, true, (22551/200000)⟩, ⟨346, true, (147517/1000000)⟩, ⟨268, true, (101413/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 97, [25, 77, 24, 82, 91, 44, 42], ⟨148, true, (44401/200000)⟩⟩, ⟨.polynomial 28, [91, 78, 25, 79, 19, 45, 63], ⟨379, true, (136933/1000000)⟩⟩, ⟨.polynomial 29, [43, 11, 98], ⟨24, true, (11889/31250)⟩⟩, ⟨.polynomial 77, [106, 11, 91], ⟨39, true, (195699/500000)⟩⟩, ⟨.polynomial 90, [54, 4, 86], ⟨49, true, (5188/15625)⟩⟩, ⟨.polynomial 91, [104, 16, 93], ⟨239, true, (346671/1000000)⟩⟩, ⟨.polynomial 78, [100, 13, 8], ⟨258, true, (99671/250000)⟩⟩, ⟨.polynomial 92, [13, 96, 54], ⟨134, true, (440223/1000000)⟩⟩]
def state63 : List Endpoint := [⟨134, true, (440223/1000000)⟩, ⟨258, true, (99671/250000)⟩, ⟨239, true, (346671/1000000)⟩, ⟨49, true, (5188/15625)⟩, ⟨39, true, (195699/500000)⟩, ⟨24, true, (11889/31250)⟩, ⟨379, true, (136933/1000000)⟩, ⟨148, true, (44401/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 36, [22, 6, 86], ⟨359, true, (367829/1000000)⟩⟩, ⟨.polynomial 38, [98, 57, 12], ⟨138, true, (65813/200000)⟩⟩, ⟨.polynomial 40, [25, 92, 87], ⟨489, true, (165509/500000)⟩⟩, ⟨.polynomial 95, [38, 87], ⟨47, true, (111463/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨145, false, (559777/1000000)⟩⟩, ⟨.polynomial 45, [26], ⟨135, false, (436259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 21, 114, 55, 46, 42, 99], ⟨456, true, (172827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 22, 115, 56, 27, 112, 14], ⟨146, true, (50007/250000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (50007/250000)⟩, ⟨456, true, (172827/1000000)⟩, ⟨135, false, (436259/500000)⟩, ⟨145, false, (559777/1000000)⟩, ⟨47, true, (111463/1000000)⟩, ⟨489, true, (165509/500000)⟩, ⟨138, true, (65813/200000)⟩, ⟨359, true, (367829/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 23, 116, 57, 4, 43, 31], ⟨467, true, (156877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 24, 117, 58, 12, 112, 6], ⟨469, true, (195263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [92, 25, 118, 59, 18, 28, 95], ⟨679, true, (27979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 57, 50, 122, 120, 42, 99], ⟨169, true, (52449/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 34, 122, 55, 121, 43, 100], ⟨179, true, (15637/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [93, 69, 121, 124, 61, 55, 25], ⟨167, true, (166733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [93, 5, 114, 118, 127, 34, 62], ⟨16, true, (100521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [93, 105, 33, 50, 17, 89], ⟨379, false, (93429/250000)⟩⟩]
def state65 : List Endpoint := [⟨379, false, (93429/250000)⟩, ⟨16, true, (100521/1000000)⟩, ⟨167, true, (166733/1000000)⟩, ⟨179, true, (15637/125000)⟩, ⟨169, true, (52449/250000)⟩, ⟨679, true, (27979/250000)⟩, ⟨469, true, (195263/500000)⟩, ⟨467, true, (156877/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨379, false, (93429/250000)⟩, ⟨16, true, (100521/1000000)⟩, ⟨167, true, (166733/1000000)⟩, ⟨179, true, (15637/125000)⟩, ⟨169, true, (52449/250000)⟩, ⟨679, true, (27979/250000)⟩, ⟨469, true, (195263/500000)⟩, ⟨467, true, (156877/1000000)⟩, ⟨146, true, (50007/250000)⟩, ⟨456, true, (172827/1000000)⟩, ⟨135, false, (436259/500000)⟩, ⟨145, false, (559777/1000000)⟩, ⟨47, true, (111463/1000000)⟩, ⟨489, true, (165509/500000)⟩, ⟨138, true, (65813/200000)⟩, ⟨359, true, (367829/1000000)⟩, ⟨134, true, (440223/1000000)⟩, ⟨258, true, (99671/250000)⟩, ⟨239, true, (346671/1000000)⟩, ⟨39, true, (195699/500000)⟩, ⟨24, true, (11889/31250)⟩, ⟨379, true, (136933/1000000)⟩, ⟨148, true, (44401/200000)⟩, ⟨689, true, (58339/250000)⟩, ⟨568, true, (204271/1000000)⟩, ⟨168, true, (114091/1000000)⟩, ⟨178, true, (49727/250000)⟩, ⟨578, true, (22551/200000)⟩, ⟨346, true, (147517/1000000)⟩, ⟨268, true, (101413/1000000)⟩, ⟨69, true, (102699/500000)⟩, ⟨279, true, (170763/1000000)⟩, ⟨14, true, (2629/20000)⟩, ⟨345, true, (63741/500000)⟩, ⟨248, true, (149307/1000000)⟩, ⟨156, true, (176231/500000)⟩, ⟨139, true, (49349/125000)⟩, ⟨247, true, (13697/40000)⟩, ⟨56, true, (338423/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨347, true, (176891/1000000)⟩, ⟨356, true, (2236/15625)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 40, 44, 47, 51, 55, 57, 60, 62, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [56, 67, 31, 37, 34, 13], ⟨478, true, (72591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 9, 75, 29, 92, 21, 91], ⟨26, true, (130077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 69, 23, 42, 45, 34, 88], ⟨17, true, (4047/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 38, 77, 44, 48, 14], ⟨456, false, (99399/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [55, 8, 77, 78, 79, 19], ⟨356, true, (35779/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [56, 9, 78, 79, 81, 27, 18], ⟨468, true, (35617/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [57, 10, 79, 80, 16, 71], ⟨156, false, (624783/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 10, 74, 75, 1, 32, 30], ⟨678, true, (139531/1000000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (139531/1000000)⟩, ⟨156, false, (624783/1000000)⟩, ⟨468, true, (35617/250000)⟩, ⟨356, true, (35779/250000)⟩, ⟨456, false, (99399/250000)⟩, ⟨17, true, (4047/40000)⟩, ⟨26, true, (130077/1000000)⟩, ⟨478, true, (72591/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [57, 70, 75, 7, 36, 50, 81], ⟨367, true, (104461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 73, 75, 42, 25, 37], ⟨347, true, (22127/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 36, 37, 76, 48, 11, 95], ⟨67, true, (152873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 73, 74, 38, 100, 50, 30], ⟨37, true, (37427/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 74, 75, 39, 87, 26, 48], ⟨137, true, (389571/1000000)⟩⟩, ⟨.polynomial 96, [25, 100, 84], ⟨45, true, (297463/1000000)⟩⟩, ⟨.polynomial 51, [101, 3, 78], ⟨56, true, (338873/1000000)⟩⟩, ⟨.polynomial 52, [99, 94, 10], ⟨235, true, (82279/250000)⟩⟩]
def state67 : List Endpoint := [⟨235, true, (82279/250000)⟩, ⟨56, true, (338873/1000000)⟩, ⟨45, true, (297463/1000000)⟩, ⟨137, true, (389571/1000000)⟩, ⟨37, true, (37427/100000)⟩, ⟨67, true, (152873/1000000)⟩, ⟨347, true, (22127/125000)⟩, ⟨367, true, (104461/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 93, [100, 93, 7], ⟨237, true, (290461/1000000)⟩⟩, ⟨.polynomial 53, [98, 96, 26], ⟨245, true, (358827/1000000)⟩⟩, ⟨.polynomial 54, [99, 95, 25], ⟨247, true, (342877/1000000)⟩⟩, ⟨.polynomial 57, [96, 48, 11], ⟨278, true, (41743/125000)⟩⟩, ⟨.polynomial 83, [48, 94, 28], ⟨134, true, (88109/200000)⟩⟩, ⟨.polynomial 84, [11, 42, 88], ⟨349, true, (406949/1000000)⟩⟩, ⟨.polynomial 60, [96, 95, 26], ⟨139, true, (98949/250000)⟩⟩, ⟨.polynomial 61, [91, 90, 26], ⟨149, true, (38887/125000)⟩⟩]
def state68 : List Endpoint := [⟨149, true, (38887/125000)⟩, ⟨139, true, (98949/250000)⟩, ⟨349, true, (406949/1000000)⟩, ⟨134, true, (88109/200000)⟩, ⟨278, true, (41743/125000)⟩, ⟨247, true, (342877/1000000)⟩, ⟨245, true, (358827/1000000)⟩, ⟨237, true, (290461/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 62, [23, 91, 86], ⟨489, true, (165591/500000)⟩⟩, ⟨.polynomial 63, [91, 89, 27], ⟨156, true, (352733/1000000)⟩⟩, ⟨.polynomial 85, [90, 89, 31], ⟨569, true, (74479/250000)⟩⟩, ⟨.polynomial 3, [110, 107, 45, 61, 81], ⟨234, true, (33177/250000)⟩⟩, ⟨.polynomial 64, [61, 42, 104, 103, 74], ⟨358, true, (1477/10000)⟩⟩, ⟨.polynomial 86, [105, 6, 7, 43, 75], ⟨389, true, (14799/62500)⟩⟩, ⟨.polynomial 65, [2, 100, 12, 106, 75], ⟨248, true, (37347/250000)⟩⟩, ⟨.polynomial 66, [12, 6, 0, 98, 87], ⟨478, true, (5817/40000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (5817/40000)⟩, ⟨248, true, (37347/250000)⟩, ⟨389, true, (14799/62500)⟩, ⟨358, true, (1477/10000)⟩, ⟨234, true, (33177/250000)⟩, ⟨569, true, (74479/250000)⟩, ⟨156, true, (352733/1000000)⟩, ⟨489, true, (165591/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨478, true, (5817/40000)⟩, ⟨248, true, (37347/250000)⟩, ⟨389, true, (14799/62500)⟩, ⟨358, true, (1477/10000)⟩, ⟨569, true, (74479/250000)⟩, ⟨156, true, (352733/1000000)⟩, ⟨489, true, (165591/500000)⟩, ⟨149, true, (38887/125000)⟩, ⟨139, true, (98949/250000)⟩, ⟨134, true, (88109/200000)⟩, ⟨278, true, (41743/125000)⟩, ⟨247, true, (342877/1000000)⟩, ⟨245, true, (358827/1000000)⟩, ⟨237, true, (290461/1000000)⟩, ⟨235, true, (82279/250000)⟩, ⟨56, true, (338873/1000000)⟩, ⟨45, true, (297463/1000000)⟩, ⟨137, true, (389571/1000000)⟩, ⟨37, true, (37427/100000)⟩, ⟨468, true, (35617/250000)⟩, ⟨356, true, (35779/250000)⟩, ⟨456, false, (99399/250000)⟩, ⟨17, true, (4047/40000)⟩, ⟨26, true, (130077/1000000)⟩, ⟨379, false, (93429/250000)⟩, ⟨16, true, (100521/1000000)⟩, ⟨179, true, (15637/125000)⟩, ⟨469, true, (195263/500000)⟩, ⟨146, true, (50007/250000)⟩, ⟨135, false, (436259/500000)⟩, ⟨47, true, (111463/1000000)⟩, ⟨138, true, (65813/200000)⟩, ⟨359, true, (367829/1000000)⟩, ⟨258, true, (99671/250000)⟩, ⟨379, true, (136933/1000000)⟩, ⟨568, true, (204271/1000000)⟩, ⟨69, true, (102699/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (203965680713/250000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨129, false, (52027062133/100000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 32, 33, 35, 38, 40, 42, 44, 46, 47, 49, 53, 56, 62, 71, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 9, [84, 73, 82, 14, 55], ⟨357, true, (68949/500000)⟩⟩, ⟨.polynomial 68, [71, 66, 4, 68, 45], ⟨345, true, (1992/15625)⟩⟩, ⟨.polynomial 10, [87, 9, 83, 79, 52], ⟨14, true, (26297/200000)⟩⟩, ⟨.polynomial 87, [79, 7, 77, 30, 24], ⟨269, true, (16103/100000)⟩⟩, ⟨.polynomial 94, [17, 66, 15, 38, 52], ⟨279, true, (170973/1000000)⟩⟩, ⟨.polynomial 17, [6, 41, 11, 28, 80, 85, 54], ⟨46, true, (78907/500000)⟩⟩, ⟨.polynomial 70, [66, 89, 14, 21, 38, 31, 35], ⟨69, true, (20601/100000)⟩⟩, ⟨.polynomial 71, [72, 86, 10, 83, 78, 81, 48], ⟨268, true, (50709/500000)⟩⟩]
def state70 : List Endpoint := [⟨268, true, (50709/500000)⟩, ⟨69, true, (20601/100000)⟩, ⟨46, true, (78907/500000)⟩, ⟨279, true, (170973/1000000)⟩, ⟨269, true, (16103/100000)⟩, ⟨14, true, (26297/200000)⟩, ⟨345, true, (1992/15625)⟩, ⟨357, true, (68949/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 24, [9, 76, 14, 87, 83, 46, 57], ⟨346, true, (36897/250000)⟩⟩, ⟨.polynomial 72, [82, 15, 19, 73, 42, 71, 60], ⟨578, true, (11289/100000)⟩⟩, ⟨.polynomial 88, [81, 36, 16, 27, 12, 73, 57], ⟨178, true, (49847/250000)⟩⟩, ⟨.polynomial 26, [81, 91, 51, 49, 50, 46, 64], ⟨168, true, (114141/1000000)⟩⟩, ⟨.polynomial 74, [10, 0, 79, 50, 82, 31, 54], ⟨568, true, (102257/500000)⟩⟩, ⟨.polynomial 75, [97, 39, 53, 47, 52, 71, 42], ⟨79, true, (127991/1000000)⟩⟩, ⟨.polynomial 97, [23, 71, 45, 76, 85, 40, 38], ⟨148, true, (222649/1000000)⟩⟩, ⟨.polynomial 28, [85, 72, 46, 73, 18, 41, 59], ⟨379, true, (136977/1000000)⟩⟩]
def state71 : List Endpoint := [⟨379, true, (136977/1000000)⟩, ⟨148, true, (222649/1000000)⟩, ⟨79, true, (127991/1000000)⟩, ⟨568, true, (102257/500000)⟩, ⟨168, true, (114141/1000000)⟩, ⟨178, true, (49847/250000)⟩, ⟨578, true, (11289/100000)⟩, ⟨346, true, (36897/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 29, [39, 10, 92], ⟨24, true, (380891/1000000)⟩⟩, ⟨.polynomial 77, [100, 10, 85], ⟨39, true, (39201/100000)⟩⟩, ⟨.polynomial 90, [48, 4, 80], ⟨49, true, (166227/500000)⟩⟩, ⟨.polynomial 91, [98, 15, 87], ⟨239, true, (34703/100000)⟩⟩, ⟨.polynomial 92, [11, 89, 48], ⟨134, true, (55077/125000)⟩⟩, ⟨.polynomial 36, [20, 5, 79], ⟨359, true, (2943/8000)⟩⟩, ⟨.polynomial 38, [91, 60, 10], ⟨138, true, (65823/200000)⟩⟩, ⟨.polynomial 40, [23, 85, 80], ⟨489, true, (13257/40000)⟩⟩]
def state72 : List Endpoint := [⟨489, true, (13257/40000)⟩, ⟨138, true, (65823/200000)⟩, ⟨359, true, (2943/8000)⟩, ⟨134, true, (55077/125000)⟩, ⟨239, true, (34703/100000)⟩, ⟨49, true, (166227/500000)⟩, ⟨39, true, (39201/100000)⟩, ⟨24, true, (380891/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 95, [35, 80], ⟨47, true, (11161/100000)⟩⟩, ⟨.polynomial 44, [4], ⟨145, false, (69923/125000)⟩⟩, ⟨.polynomial 45, [24], ⟨135, false, (13633/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 19, 107, 50, 43, 39, 92], ⟨456, true, (43223/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 20, 108, 51, 25, 105, 13], ⟨146, true, (200213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 21, 109, 52, 4, 40, 29], ⟨467, true, (7857/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 22, 110, 53, 11, 105, 6], ⟨469, true, (39087/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 23, 111, 54, 17, 26, 88], ⟨679, true, (111981/1000000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (111981/1000000)⟩, ⟨469, true, (39087/100000)⟩, ⟨467, true, (7857/50000)⟩, ⟨146, true, (200213/1000000)⟩, ⟨456, true, (43223/250000)⟩, ⟨135, false, (13633/15625)⟩, ⟨145, false, (69923/125000)⟩, ⟨47, true, (11161/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨679, true, (111981/1000000)⟩, ⟨469, true, (39087/100000)⟩, ⟨467, true, (7857/50000)⟩, ⟨146, true, (200213/1000000)⟩, ⟨456, true, (43223/250000)⟩, ⟨135, false, (13633/15625)⟩, ⟨145, false, (69923/125000)⟩, ⟨47, true, (11161/100000)⟩, ⟨489, true, (13257/40000)⟩, ⟨138, true, (65823/200000)⟩, ⟨359, true, (2943/8000)⟩, ⟨239, true, (34703/100000)⟩, ⟨39, true, (39201/100000)⟩, ⟨24, true, (380891/1000000)⟩, ⟨379, true, (136977/1000000)⟩, ⟨568, true, (102257/500000)⟩, ⟨178, true, (49847/250000)⟩, ⟨578, true, (11289/100000)⟩, ⟨346, true, (36897/250000)⟩, ⟨279, true, (170973/1000000)⟩, ⟨345, true, (1992/15625)⟩, ⟨357, true, (68949/500000)⟩, ⟨248, true, (37347/250000)⟩, ⟨156, true, (352733/1000000)⟩, ⟨139, true, (98949/250000)⟩, ⟨247, true, (342877/1000000)⟩, ⟨56, true, (338873/1000000)⟩, ⟨137, true, (389571/1000000)⟩, ⟨37, true, (37427/100000)⟩, ⟨356, true, (35779/250000)⟩, ⟨17, true, (4047/40000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (170850329081/250000000000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨38, false, (547151136237/1000000000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 23, 27, 30, 31, 33, 37, 40, 43, 47, 49, 50, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 29, 26, 73, 71, 24, 52], ⟨169, true, (10517/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 22, 73, 29, 72, 25, 53], ⟨179, true, (62601/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 34, 72, 75, 32, 29, 18], ⟨167, true, (166887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [46, 57, 22, 28, 25, 11], ⟨478, true, (1819/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 7, 64, 22, 80, 17, 79], ⟨26, true, (65067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 28, 65, 34, 40, 11], ⟨456, false, (99331/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [46, 5, 65, 66, 67, 16], ⟨356, true, (71561/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 56, 61, 3, 25, 39, 66], ⟨367, true, (10447/100000)⟩⟩]
def state74 : List Endpoint := [⟨367, true, (10447/100000)⟩, ⟨356, true, (71561/500000)⟩, ⟨456, false, (99331/250000)⟩, ⟨26, true, (65067/500000)⟩, ⟨478, true, (1819/12500)⟩, ⟨167, true, (166887/1000000)⟩, ⟨179, true, (62601/500000)⟩, ⟨169, true, (10517/50000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 57, 58, 25, 82, 39, 20], ⟨37, true, (374387/1000000)⟩⟩, ⟨.polynomial 96, [16, 81, 66], ⟨45, true, (29761/100000)⟩⟩, ⟨.polynomial 52, [79, 75, 3], ⟨235, true, (164561/500000)⟩⟩, ⟨.polynomial 93, [80, 74, 3], ⟨237, true, (29047/100000)⟩⟩, ⟨.polynomial 53, [79, 77, 16], ⟨245, true, (89723/250000)⟩⟩, ⟨.polynomial 54, [80, 76, 15], ⟨247, true, (17157/50000)⟩⟩, ⟨.polynomial 60, [74, 73, 13], ⟨139, true, (19817/50000)⟩⟩, ⟨.polynomial 62, [11, 69, 64], ⟨489, true, (1036/3125)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (1036/3125)⟩, ⟨139, true, (19817/50000)⟩, ⟨247, true, (17157/50000)⟩, ⟨245, true, (89723/250000)⟩, ⟨237, true, (29047/100000)⟩, ⟨235, true, (164561/500000)⟩, ⟨45, true, (29761/100000)⟩, ⟨37, true, (374387/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 63, [69, 67, 13], ⟨156, true, (352887/1000000)⟩⟩, ⟨.polynomial 85, [68, 67, 17], ⟨569, true, (297981/1000000)⟩⟩, ⟨.polynomial 3, [86, 84, 29, 40, 60], ⟨234, true, (132801/1000000)⟩⟩, ⟨.polynomial 64, [39, 28, 81, 80, 55], ⟨358, true, (147711/1000000)⟩⟩, ⟨.polynomial 65, [1, 76, 7, 82, 55], ⟨248, true, (37359/250000)⟩⟩, ⟨.polynomial 66, [7, 5, 0, 75, 64], ⟨478, true, (72831/500000)⟩⟩, ⟨.polynomial 9, [96, 86, 94, 11, 69], ⟨357, true, (137899/1000000)⟩⟩, ⟨.polynomial 68, [84, 79, 3, 81, 61], ⟨345, true, (127491/1000000)⟩⟩]
def state76 : List Endpoint := [⟨345, true, (127491/1000000)⟩, ⟨357, true, (137899/1000000)⟩, ⟨478, true, (72831/500000)⟩, ⟨248, true, (37359/250000)⟩, ⟨358, true, (147711/1000000)⟩, ⟨234, true, (132801/1000000)⟩, ⟨569, true, (297981/1000000)⟩, ⟨156, true, (352887/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨345, true, (127491/1000000)⟩, ⟨357, true, (137899/1000000)⟩, ⟨478, true, (72831/500000)⟩, ⟨248, true, (37359/250000)⟩, ⟨358, true, (147711/1000000)⟩, ⟨569, true, (297981/1000000)⟩, ⟨156, true, (352887/1000000)⟩, ⟨489, true, (1036/3125)⟩, ⟨139, true, (19817/50000)⟩, ⟨247, true, (17157/50000)⟩, ⟨245, true, (89723/250000)⟩, ⟨237, true, (29047/100000)⟩, ⟨45, true, (29761/100000)⟩, ⟨37, true, (374387/1000000)⟩, ⟨356, true, (71561/500000)⟩, ⟨456, false, (99331/250000)⟩, ⟨26, true, (65067/500000)⟩, ⟨179, true, (62601/500000)⟩, ⟨469, true, (39087/100000)⟩, ⟨146, true, (200213/1000000)⟩, ⟨135, false, (13633/15625)⟩, ⟨47, true, (11161/100000)⟩, ⟨138, true, (65823/200000)⟩, ⟨379, true, (136977/1000000)⟩, ⟨568, true, (102257/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨35, false, (874459/1000000)⟩, ⟨28, false, (568993271001/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 25, 27, 29, 31, 33, 38, 39, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 87, [54, 5, 52, 18, 15], ⟨269, true, (40309/250000)⟩⟩, ⟨.polynomial 94, [12, 44, 10, 24, 34], ⟨279, true, (171093/1000000)⟩⟩, ⟨.polynomial 71, [47, 58, 6, 56, 51, 54, 31], ⟨268, true, (101421/1000000)⟩⟩, ⟨.polynomial 24, [6, 49, 10, 59, 56, 29, 37], ⟨346, true, (147629/1000000)⟩⟩, ⟨.polynomial 26, [52, 61, 32, 30, 31, 28, 40], ⟨168, true, (114171/1000000)⟩⟩, ⟨.polynomial 75, [65, 22, 33, 28, 32, 45, 25], ⟨79, true, (128081/1000000)⟩⟩, ⟨.polynomial 28, [54, 45, 28, 46, 10, 23, 37], ⟨379, true, (137003/1000000)⟩⟩, ⟨.polynomial 90, [28, 1, 50], ⟨49, true, (332691/1000000)⟩⟩]
def state77 : List Endpoint := [⟨49, true, (332691/1000000)⟩, ⟨379, true, (137003/1000000)⟩, ⟨79, true, (128081/1000000)⟩, ⟨168, true, (114171/1000000)⟩, ⟨346, true, (147629/1000000)⟩, ⟨268, true, (101421/1000000)⟩, ⟨279, true, (171093/1000000)⟩, ⟨269, true, (40309/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [64, 7, 54], ⟨239, true, (86809/250000)⟩⟩, ⟨.polynomial 92, [5, 56, 28], ⟨134, true, (220421/500000)⟩⟩, ⟨.polynomial 38, [57, 36, 5], ⟨138, true, (65829/200000)⟩⟩, ⟨.polynomial 40, [13, 54, 50], ⟨489, true, (165831/500000)⟩⟩, ⟨.polynomial 95, [21, 50], ⟨47, true, (6981/62500)⟩⟩, ⟨.polynomial 44, [3], ⟨145, false, (279579/500000)⟩⟩, ⟨.polynomial 45, [14], ⟨135, false, (872509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 12, 72, 31, 27, 25, 60], ⟨456, true, (17293/100000)⟩⟩]
def state78 : List Endpoint := [⟨456, true, (17293/100000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨145, false, (279579/500000)⟩, ⟨47, true, (6981/62500)⟩, ⟨489, true, (165831/500000)⟩, ⟨138, true, (65829/200000)⟩, ⟨134, true, (220421/500000)⟩, ⟨239, true, (86809/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 13, 73, 32, 3, 25, 18], ⟨467, true, (157293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [54, 14, 74, 33, 9, 70, 5], ⟨469, true, (97767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [55, 15, 75, 34, 12, 16, 57], ⟨679, true, (112017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 20, 78, 32, 77, 27, 61], ⟨179, true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [55, 63, 18, 29, 23, 8], ⟨478, true, (72859/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [6, 27, 68, 35, 50, 7], ⟨456, false, (24823/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 61, 65, 1, 18, 48, 68], ⟨367, true, (26119/250000)⟩⟩, ⟨.polynomial 93, [79, 73, 0], ⟨237, true, (72619/250000)⟩⟩]
def state79 : List Endpoint := [⟨237, true, (72619/250000)⟩, ⟨367, true, (26119/250000)⟩, ⟨456, false, (24823/62500)⟩, ⟨478, true, (72859/500000)⟩, ⟨179, true, (6263/50000)⟩, ⟨679, true, (112017/1000000)⟩, ⟨469, true, (97767/250000)⟩, ⟨467, true, (157293/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨237, true, (72619/250000)⟩, ⟨456, false, (24823/62500)⟩, ⟨478, true, (72859/500000)⟩, ⟨179, true, (6263/50000)⟩, ⟨679, true, (112017/1000000)⟩, ⟨469, true, (97767/250000)⟩, ⟨467, true, (157293/1000000)⟩, ⟨456, true, (17293/100000)⟩, ⟨138, true, (65829/200000)⟩, ⟨239, true, (86809/250000)⟩, ⟨379, true, (137003/1000000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨357, true, (137899/1000000)⟩, ⟨248, true, (37359/250000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (33179630203/40000000000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨347, false, (432605716393/1000000000000)⟩, ⟨289, false, (876377/1000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 2, 3, 4, 5, 6, 7, 8, 13, 15, 17, 24, 25, 27, 49, 50, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 53, [36, 34, 7], ⟨245, true, (35893/100000)⟩⟩, ⟨.polynomial 54, [37, 33, 7], ⟨247, true, (343293/1000000)⟩⟩, ⟨.polynomial 61, [29, 28, 5], ⟨149, true, (15563/50000)⟩⟩, ⟨.polynomial 62, [5, 29, 26], ⟨489, true, (165859/500000)⟩⟩, ⟨.polynomial 85, [29, 28, 8], ⟨569, true, (298017/1000000)⟩⟩, ⟨.polynomial 3, [42, 40, 14, 18, 26], ⟨234, true, (26571/200000)⟩⟩, ⟨.polynomial 64, [17, 14, 37, 36, 23], ⟨358, true, (73859/500000)⟩⟩, ⟨.polynomial 65, [1, 35, 6, 38, 23], ⟨248, true, (18683/125000)⟩⟩]
def state80 : List Endpoint := [⟨248, true, (18683/125000)⟩, ⟨358, true, (73859/500000)⟩, ⟨234, true, (26571/200000)⟩, ⟨569, true, (298017/1000000)⟩, ⟨489, true, (165859/500000)⟩, ⟨149, true, (15563/50000)⟩, ⟨247, true, (343293/1000000)⟩, ⟨245, true, (35893/100000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 66, [6, 4, 0, 34, 30], ⟨478, true, (729/5000)⟩⟩, ⟨.polynomial 87, [45, 4, 43, 14, 10], ⟨269, true, (80677/500000)⟩⟩, ⟨.polynomial 94, [10, 36, 8, 20, 30], ⟨279, true, (171163/1000000)⟩⟩, ⟨.polynomial 24, [3, 40, 7, 49, 46, 26, 32], ⟨346, true, (147653/1000000)⟩⟩, ⟨.polynomial 28, [42, 35, 20, 36, 5, 15, 30], ⟨379, true, (68509/500000)⟩⟩, ⟨.polynomial 91, [51, 3, 42], ⟨239, true, (173677/500000)⟩⟩, ⟨.polynomial 36, [26, 1, 38], ⟨359, true, (367917/1000000)⟩⟩, ⟨.polynomial 40, [6, 41, 38], ⟨489, true, (1659/5000)⟩⟩]
def state81 : List Endpoint := [⟨489, true, (1659/5000)⟩, ⟨359, true, (367917/1000000)⟩, ⟨239, true, (173677/500000)⟩, ⟨379, true, (68509/500000)⟩, ⟨346, true, (147653/1000000)⟩, ⟨279, true, (171163/1000000)⟩, ⟨269, true, (80677/500000)⟩, ⟨478, true, (729/5000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨489, true, (1659/5000)⟩, ⟨359, true, (367917/1000000)⟩, ⟨239, true, (173677/500000)⟩, ⟨346, true, (147653/1000000)⟩, ⟨279, true, (171163/1000000)⟩, ⟨248, true, (18683/125000)⟩, ⟨149, true, (15563/50000)⟩, ⟨247, true, (343293/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨489, false, (338741782333/500000000000)⟩, ⟨249, false, (876377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 4, 5, 8, 13, 14, 30, 31, 35, 38, 39, 42, 45, 47, 48, 49, 54, 55] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [11, 13, 4, 7, 5, 0], ⟨478, true, (145833/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [11, 13, 14, 0, 4, 10, 15], ⟨367, true, (104479/1000000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (104479/1000000)⟩, ⟨478, true, (145833/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-173677/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-367917/1000000),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-1659/5000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-15563/50000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-104479/1000000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-343293/1000000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
def factor17 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (173677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((173677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨359, true, (367917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((367917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (1659/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((1659/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (15563/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((15563/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (104479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((104479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (343293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((343293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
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

def terminalBox : Box := [((30973/250000),(71813/125000)), ((61817/500000),(263459/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(437127/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(219027/250000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((773077/1000000),1), ((134689/1000000),(528219/1000000)), ((61817/500000),(101271/200000)), ((367867/500000),1)]

def box0 : Box := [((123857/1000000),(114919/200000)), ((123623/1000000),(105421/200000)), ((605651/1000000),(43717/50000)), ((212237/500000),(874459/1000000)), ((605651/1000000),(874459/1000000)), ((212237/500000),(876143/1000000)), ((144853/500000),(729183/1000000)), ((123881/1000000),(468599/1000000)), ((7818/15625),(181623/250000)), ((28677/50000),(10501/12500)), ((772599/1000000),1), ((33593/250000),(528431/1000000)), ((123623/1000000),(253271/500000)), ((367867/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(33593/250000)⟩, ⟨1,1,false,(105421/200000)⟩, ⟨2,2,false,(43717/50000)⟩, ⟨2,10,true,(772599/1000000)⟩, ⟨3,12,false,(253271/500000)⟩, ⟨4,11,false,(528431/1000000)⟩, ⟨5,13,true,(367867/500000)⟩, ⟨6,7,true,(123881/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123857/1000000),(114919/200000)), ((123623/1000000),(105421/200000)), ((302989/500000),(43717/50000)), ((212237/500000),(874459/1000000)), ((302989/500000),(874459/1000000)), ((212237/500000),(876143/1000000)), ((7247/25000),(72817/100000)), ((123881/1000000),(468213/1000000)), ((7818/15625),(725853/1000000)), ((574187/1000000),(167983/200000)), ((772599/1000000),1), ((33593/250000),(528431/1000000)), ((123623/1000000),(253271/500000)), ((367867/500000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(7247/25000)⟩, ⟨8,6,false,(72817/100000)⟩, ⟨9,7,false,(468213/1000000)⟩, ⟨10,9,false,(167983/200000)⟩, ⟨11,9,true,(574187/1000000)⟩, ⟨12,4,true,(302989/500000)⟩, ⟨12,8,false,(725853/1000000)⟩, ⟨13,2,true,(302989/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123881/1000000),(574537/1000000)), ((123623/1000000),(263493/500000)), ((302989/500000),(27321/31250)), ((212237/500000),(43717/50000)), ((302989/500000),(43717/50000)), ((212237/500000),(876119/1000000)), ((7247/25000),(72817/100000)), ((123881/1000000),(468213/1000000)), ((7818/15625),(725853/1000000)), ((574187/1000000),(167983/200000)), ((772599/1000000),1), ((16831/125000),(528431/1000000)), ((123623/1000000),(253271/500000)), ((367867/500000),1)]
def cutGroup2 : List Cut := [⟨13,4,false,(43717/50000)⟩, ⟨14,0,true,(123881/1000000)⟩, ⟨15,5,false,(876119/1000000)⟩, ⟨16,3,false,(43717/50000)⟩, ⟨17,0,false,(574537/1000000)⟩, ⟨0,11,true,(16831/125000)⟩, ⟨1,1,false,(263493/500000)⟩, ⟨2,2,false,(27321/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123881/1000000),(574537/1000000)), ((123623/1000000),(263493/500000)), ((302989/500000),(27321/31250)), ((212237/500000),(43717/50000)), ((302989/500000),(43717/50000)), ((212237/500000),(876119/1000000)), ((144959/500000),(181997/250000)), ((30973/250000),(468127/1000000)), ((7818/15625),(725853/1000000)), ((574187/1000000),(104983/125000)), ((773023/1000000),1), ((16831/125000),(264141/500000)), ((123623/1000000),(506423/1000000)), ((367867/500000),1)]
def cutGroup3 : List Cut := [⟨2,10,true,(773023/1000000)⟩, ⟨3,12,false,(506423/1000000)⟩, ⟨4,11,false,(264141/500000)⟩, ⟨6,7,true,(30973/250000)⟩, ⟨7,6,true,(144959/500000)⟩, ⟨8,6,false,(181997/250000)⟩, ⟨9,7,false,(468127/1000000)⟩, ⟨10,9,false,(104983/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30973/250000),(574537/1000000)), ((61817/500000),(263493/500000)), ((121201/200000),(27321/31250)), ((212237/500000),(43717/50000)), ((121201/200000),(27321/31250)), ((212237/500000),(219027/250000)), ((144959/500000),(181997/250000)), ((30973/250000),(468127/1000000)), ((7818/15625),(725717/1000000)), ((574187/1000000),(104983/125000)), ((773023/1000000),1), ((16831/125000),(264141/500000)), ((61817/500000),(506423/1000000)), ((367867/500000),1)]
def cutGroup4 : List Cut := [⟨12,4,true,(121201/200000)⟩, ⟨12,8,false,(725717/1000000)⟩, ⟨13,2,true,(121201/200000)⟩, ⟨13,4,false,(27321/31250)⟩, ⟨14,0,true,(30973/250000)⟩, ⟨15,5,false,(219027/250000)⟩, ⟨18,12,true,(61817/500000)⟩, ⟨19,1,true,(61817/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30973/250000),(71813/125000)), ((61817/500000),(263459/500000)), ((121201/200000),(437127/500000)), ((212237/500000),(27321/31250)), ((121201/200000),(27321/31250)), ((212237/500000),(219027/250000)), ((144959/500000),(181997/250000)), ((30973/250000),(468127/1000000)), ((7818/15625),(725717/1000000)), ((574187/1000000),(104983/125000)), ((773077/1000000),1), ((134689/1000000),(528219/1000000)), ((61817/500000),(101271/200000)), ((367867/500000),1)]
def cutGroup5 : List Cut := [⟨16,3,false,(27321/31250)⟩, ⟨17,0,false,(71813/125000)⟩, ⟨0,11,true,(134689/1000000)⟩, ⟨1,1,false,(263459/500000)⟩, ⟨2,2,false,(437127/500000)⟩, ⟨2,10,true,(773077/1000000)⟩, ⟨3,12,false,(101271/200000)⟩, ⟨4,11,false,(528219/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((30973/250000),(71813/125000)), ((61817/500000),(263459/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(27321/31250)), ((606021/1000000),(437127/500000)), ((212237/500000),(219027/250000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((773077/1000000),1), ((134689/1000000),(528219/1000000)), ((61817/500000),(101271/200000)), ((367867/500000),1)]
def cutGroup6 : List Cut := [⟨7,6,true,(289937/1000000)⟩, ⟨8,6,false,(727943/1000000)⟩, ⟨9,7,false,(93617/200000)⟩, ⟨10,9,false,(167967/200000)⟩, ⟨12,4,true,(606021/1000000)⟩, ⟨12,8,false,(725639/1000000)⟩, ⟨13,2,true,(606021/1000000)⟩, ⟨13,4,false,(437127/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨16,3,false,(437127/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(7818/15625),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmppmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmmh
