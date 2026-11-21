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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmph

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

def splitBox : Box := [((31/251),(31657/55000)), ((31/251),(17149/31250)), ((14101/31250),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((16577/62500),(73941/100000)), ((31/251),(241291/500000)), ((198269/400000),(73941/100000)), ((258709/500000),(220/251)), ((163501/200000),1), ((31/251),(31657/55000)), ((31/251),(552791/1000000)), ((79179/100000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1293914154983/5522000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2666082605791/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((319901/5500000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((853349831099/10040000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((33989989/393756250))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1225102386017/5522000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-115069169059/25100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-112330489471/2510000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4064109541459/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1213272773/2200000000)⟩, ⟨357, false, (38234481/100400000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (34695067/62750000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (1225102386017/5522000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (201789981/630010000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,5,8) false (1213272773/2200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1213272773/2200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (38234481/100400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((38234481/100400000))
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
    cap_seed hs (3,4,5) true (34695067/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((34695067/62750000))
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
    cap_seed hs (2,1,9) false (34656457/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((34656457/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (1225102386017/5522000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1225102386017/5522000000000))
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
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (201789981/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-201789981/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (-1,[137, 489]), (1,[347, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    signed_clause hs C89.terms (by simpa [C89.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 60, 33], ⟨125, true, (203929/500000)⟩⟩, ⟨.polynomial 1, [90, 82, 89, 86, 24], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [90, 57, 88, 61, 15], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [70, 64, 67, 66, 18], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [55, 48, 54, 53, 9], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [70, 43, 69, 44, 20], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [59, 45, 58, 47, 16], ⟨148, true, (23663/200000)⟩⟩, ⟨.polynomial 7, [92, 69, 86, 81, 30], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (23663/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (203929/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 44, 84, 76, 20], ⟨14, true, (118447/1000000)⟩⟩, ⟨.polynomial 9, [7, 41, 85, 60, 14], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [93, 72, 89, 82, 18], ⟨27, true, (34067/250000)⟩⟩, ⟨.polynomial 11, [93, 50, 89, 63, 18], ⟨48, true, (50531/500000)⟩⟩, ⟨.polynomial 12, [83, 6, 67, 64, 16], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [10, 49, 89, 77, 31], ⟨129, true, (56367/500000)⟩⟩, ⟨.polynomial 14, [84, 39, 69, 57, 18], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [76, 9, 70, 53, 29], ⟨589, true, (107401/1000000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (107401/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (50531/500000)⟩, ⟨27, true, (34067/250000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (118447/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 91, 79, 4, 83, 94, 38], ⟨456, true, (2829/25000)⟩⟩, ⟨.polynomial 17, [43, 86, 1, 84, 47, 4, 31], ⟨568, true, (13453/100000)⟩⟩, ⟨.polynomial 18, [67, 80, 64, 17, 66, 81, 34], ⟨167, true, (48159/500000)⟩⟩, ⟨.polynomial 19, [68, 80, 63, 18, 66, 82, 35], ⟨169, true, (119291/1000000)⟩⟩, ⟨.polynomial 20, [55, 17, 95, 84, 8, 16, 31], ⟨46, true, (25049/250000)⟩⟩, ⟨.polynomial 21, [12, 13, 58, 106, 98, 75, 30], ⟨47, true, (104463/1000000)⟩⟩, ⟨.polynomial 22, [47, 75, 64, 59, 65, 15, 24], ⟨378, true, (33193/250000)⟩⟩, ⟨.polynomial 23, [10, 51, 17, 83, 78, 60, 37], ⟨178, true, (111927/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (111927/1000000)⟩, ⟨378, true, (33193/250000)⟩, ⟨47, true, (104463/1000000)⟩, ⟨46, true, (25049/250000)⟩, ⟨169, true, (119291/1000000)⟩, ⟨167, true, (48159/500000)⟩, ⟨568, true, (13453/100000)⟩, ⟨456, true, (2829/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 99, 14, 69, 22, 6, 45], ⟨168, true, (101359/1000000)⟩⟩, ⟨.polynomial 25, [78, 50, 62, 67, 73, 19, 25], ⟨347, true, (68849/500000)⟩⟩, ⟨.polynomial 26, [15, 105, 88], ⟨25, true, (80567/250000)⟩⟩, ⟨.polynomial 27, [5, 106, 67], ⟨45, true, (290463/1000000)⟩⟩, ⟨.polynomial 28, [101, 91, 23], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 29, [102, 25, 73], ⟨239, true, (317143/1000000)⟩⟩, ⟨.polynomial 30, [97, 93, 13], ⟨245, true, (7479/25000)⟩⟩, ⟨.polynomial 31, [93, 16, 60], ⟨259, true, (317143/1000000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (317143/1000000)⟩, ⟨245, true, (7479/25000)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (290463/1000000)⟩, ⟨25, true, (80567/250000)⟩, ⟨347, true, (68849/500000)⟩, ⟨168, true, (101359/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6, 75, 66], ⟨349, true, (161849/500000)⟩⟩, ⟨.polynomial 33, [25, 76, 62], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [83, 80, 15], ⟨137, true, (141159/500000)⟩⟩, ⟨.polynomial 35, [84, 79, 15], ⟨139, true, (305291/1000000)⟩⟩, ⟨.polynomial 36, [13, 79, 61], ⟨389, true, (79693/250000)⟩⟩, ⟨.polynomial 37, [78], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 38, [89], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 106, 18, 126, 62, 58], ⟨56, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (79693/250000)⟩, ⟨139, true, (305291/1000000)⟩, ⟨137, true, (141159/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (161849/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (79693/250000)⟩, ⟨139, true, (305291/1000000)⟩, ⟨137, true, (141159/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (161849/500000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨245, true, (7479/25000)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (290463/1000000)⟩, ⟨25, true, (80567/250000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨178, true, (111927/1000000)⟩, ⟨47, true, (104463/1000000)⟩, ⟨46, true, (25049/250000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (50531/500000)⟩, ⟨27, true, (34067/250000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (118447/1000000)⟩, ⟨148, true, (23663/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 49, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86, 89, 91, 92, 93, 94, 95, 96, 97, 98, 102, 103, 104, 106, 107, 108, 111, 112, 113, 115, 116, 117, 119, 120, 122, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 79, 17, 93, 89, 81, 68], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 76, 88, 23, 92, 12], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [48, 77, 89, 24, 23, 22, 62], ⟨478, true, (48043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 76, 87, 96, 15, 12, 63], ⟨456, true, (31643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 77, 88, 97, 20, 82, 1], ⟨467, true, (126993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 32, 93, 95, 90, 9, 59], ⟨169, true, (6423/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 5, 90, 96, 92, 11, 21], ⟨167, true, (126647/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [49, 68, 94, 23, 92, 64, 61], ⟨179, true, (118069/1000000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨167, true, (126647/1000000)⟩, ⟨169, true, (6423/40000)⟩, ⟨467, true, (126993/1000000)⟩, ⟨456, true, (31643/200000)⟩, ⟨478, true, (48043/500000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [48, 4, 84, 87, 102, 32, 31], ⟨16, true, (98429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [49, 5, 85, 88, 86, 17], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [50, 6, 86, 89, 49, 69], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 67, 29, 89, 92, 79, 14], ⟨378, true, (82433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 61, 2, 85, 21, 72, 71], ⟨456, true, (158623/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 61, 31, 85, 22, 73, 72], ⟨457, true, (57437/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 69, 19, 12, 109, 27, 108], ⟨27, true, (166847/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [49, 29, 14, 81, 110, 109, 107], ⟨26, true, (118069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (118069/1000000)⟩, ⟨27, true, (166847/1000000)⟩, ⟨457, true, (57437/500000)⟩, ⟨456, true, (158623/1000000)⟩, ⟨378, true, (82433/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (98429/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [49, 10, 80, 82, 85, 23], ⟨346, true, (100833/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 11, 81, 83, 84, 23], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 12, 82, 84, 86, 43, 44], ⟨468, true, (49087/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [52, 13, 83, 85, 54, 73], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 68, 83, 8, 30, 91], ⟨279, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,1, false⟩, [53, 69, 84, 9, 55, 54], ⟨137, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 77, 80, 8, 39, 110, 13], ⟨67, true, (12789/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 15, 79, 81, 4, 37, 72], ⟨678, true, (25581/200000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (25581/200000)⟩, ⟨67, true, (12789/100000)⟩, ⟨137, false, (597/1000)⟩, ⟨279, true, (34071/250000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨468, true, (49087/500000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (100833/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨678, true, (25581/200000)⟩, ⟨67, true, (12789/100000)⟩, ⟨137, false, (597/1000)⟩, ⟨279, true, (34071/250000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨468, true, (49087/500000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (100833/1000000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (166847/1000000)⟩, ⟨456, true, (158623/1000000)⟩, ⟨378, true, (82433/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (98429/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (126647/1000000)⟩, ⟨169, true, (6423/40000)⟩, ⟨467, true, (126993/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨178, true, (111927/1000000)⟩, ⟨47, true, (104463/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (118447/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 38, 39, 40, 43, 44, 47, 48, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 51, 57, 18, 30, 14, 82], ⟨17, true, (48787/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 17, 55, 57, 70, 69, 8], ⟨347, true, (153351/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [33, 52, 17, 27, 63, 62, 61], ⟨457, true, (118069/1000000)⟩⟩, ⟨.polynomial 39, [88, 47], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 40, [13, 87, 77], ⟨25, true, (352847/1000000)⟩⟩, ⟨.polynomial 41, [13, 86, 76], ⟨28, true, (304069/1000000)⟩⟩, ⟨.polynomial 42, [90, 7, 70], ⟨37, true, (31389/100000)⟩⟩, ⟨.polynomial 43, [91, 88, 27], ⟨38, true, (304069/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨37, true, (31389/100000)⟩, ⟨28, true, (304069/1000000)⟩, ⟨25, true, (352847/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨347, true, (153351/1000000)⟩, ⟨17, true, (48787/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [34, 91, 5], ⟨45, true, (78883/250000)⟩⟩, ⟨.polynomial 45, [92, 10, 63], ⟨56, true, (31389/100000)⟩⟩, ⟨.polynomial 46, [90, 84, 16], ⟨235, true, (80571/250000)⟩⟩, ⟨.polynomial 47, [91, 24, 74], ⟨239, true, (80571/250000)⟩⟩, ⟨.polynomial 48, [88, 86, 22], ⟨245, true, (344623/1000000)⟩⟩, ⟨.polynomial 49, [89, 85, 31], ⟨247, true, (312993/1000000)⟩⟩, ⟨.polynomial 50, [87, 17, 66], ⟨259, true, (80571/250000)⟩⟩, ⟨.polynomial 51, [13, 77, 72], ⟨349, true, (339351/1000000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (339351/1000000)⟩, ⟨259, true, (80571/250000)⟩, ⟨247, true, (312993/1000000)⟩, ⟨245, true, (344623/1000000)⟩, ⟨239, true, (80571/250000)⟩, ⟨235, true, (80571/250000)⟩, ⟨56, true, (31389/100000)⟩, ⟨45, true, (78883/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [35, 78, 68], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 53, [82, 81, 33], ⟨137, true, (312647/1000000)⟩⟩, ⟨.polynomial 54, [83, 38, 42], ⟨138, true, (78107/250000)⟩⟩, ⟨.polynomial 55, [84, 82, 36], ⟨139, true, (13863/40000)⟩⟩, ⟨.polynomial 56, [31, 82, 70], ⟨389, true, (175433/500000)⟩⟩, ⟨.polynomial 57, [18, 79, 77], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 58, [80, 79, 37], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 59, [23, 74, 73], ⟨689, true, (62781/200000)⟩⟩]
def state10 : List Endpoint := [⟨689, true, (62781/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (175433/500000)⟩, ⟨139, true, (13863/40000)⟩, ⟨138, true, (78107/250000)⟩, ⟨137, true, (312647/1000000)⟩, ⟨359, true, (80571/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 1, [111, 53, 110, 109, 72], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [111, 95, 19, 52, 65], ⟨29, true, (117737/1000000)⟩⟩, ⟨.polynomial 60, [104, 101, 14, 54, 64], ⟨234, true, (113287/1000000)⟩⟩, ⟨.polynomial 3, [103, 12, 102, 101, 69], ⟨269, true, (136977/1000000)⟩⟩, ⟨.polynomial 61, [97, 9, 95, 94, 51], ⟨358, true, (28607/200000)⟩⟩, ⟨.polynomial 4, [95, 92, 12, 94, 65], ⟨356, true, (136977/1000000)⟩⟩, ⟨.polynomial 62, [26, 90, 21, 97, 52], ⟨48, true, (194043/1000000)⟩⟩, ⟨.polynomial 63, [4, 91, 18, 98, 53], ⟨248, true, (4349/31250)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (4349/31250)⟩, ⟨48, true, (194043/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨234, true, (113287/1000000)⟩, ⟨29, true, (117737/1000000)⟩, ⟨13, true, (108073/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨248, true, (4349/31250)⟩, ⟨48, true, (194043/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨234, true, (113287/1000000)⟩, ⟨29, true, (117737/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (62781/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (175433/500000)⟩, ⟨139, true, (13863/40000)⟩, ⟨137, true, (312647/1000000)⟩, ⟨359, true, (80571/250000)⟩, ⟨349, true, (339351/1000000)⟩, ⟨247, true, (312993/1000000)⟩, ⟨245, true, (344623/1000000)⟩, ⟨239, true, (80571/250000)⟩, ⟨235, true, (80571/250000)⟩, ⟨56, true, (31389/100000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (31389/100000)⟩, ⟨25, true, (352847/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (48787/500000)⟩, ⟨137, false, (597/1000)⟩, ⟨468, true, (49087/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (166847/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨47, true, (104463/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 34, 37, 40, 41, 44, 47, 52, 53, 54, 58, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [70, 63, 69, 10, 34], ⟨148, true, (110701/500000)⟩⟩, ⟨.polynomial 64, [70, 63, 16, 64, 35], ⟨489, true, (657/5000)⟩⟩, ⟨.polynomial 7, [87, 75, 85, 21, 54], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 65, [88, 62, 39, 17, 46], ⟨59, true, (113287/1000000)⟩⟩, ⟨.polynomial 66, [72, 67, 7, 14, 42], ⟨345, true, (25743/200000)⟩⟩, ⟨.polynomial 67, [8, 67, 19, 68, 39], ⟨589, true, (7071/50000)⟩⟩, ⟨.polynomial 8, [92, 15, 88, 83, 51], ⟨14, true, (30667/250000)⟩⟩, ⟨.polynomial 9, [14, 66, 89, 75, 49], ⟨15, true, (21621/200000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (21621/200000)⟩, ⟨14, true, (30667/250000)⟩, ⟨589, true, (7071/50000)⟩, ⟨345, true, (25743/200000)⟩, ⟨59, true, (113287/1000000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (657/5000)⟩, ⟨148, true, (110701/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [26, 62, 79, 72, 49], ⟨279, true, (136977/1000000)⟩⟩, ⟨.polynomial 68, [84, 63, 0, 7, 53], ⟨479, true, (94171/1000000)⟩⟩, ⟨.polynomial 69, [73, 32, 13, 45, 79, 93, 44], ⟨78, true, (43123/250000)⟩⟩, ⟨.polynomial 17, [19, 28, 5, 87, 68, 11, 57], ⟨568, true, (91363/500000)⟩⟩, ⟨.polynomial 70, [80, 40, 4, 92, 19, 86, 62], ⟨126, true, (116423/1000000)⟩⟩, ⟨.polynomial 71, [76, 93, 16, 89, 82, 87, 47], ⟨268, true, (1/10)⟩⟩, ⟨.polynomial 20, [41, 20, 95, 89, 15, 18, 58], ⟨46, true, (29287/250000)⟩⟩, ⟨.polynomial 21, [8, 12, 76, 100, 40, 10, 58], ⟨47, true, (21427/200000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (21427/200000)⟩, ⟨46, true, (29287/250000)⟩, ⟨268, true, (1/10)⟩, ⟨126, true, (116423/1000000)⟩, ⟨568, true, (91363/500000)⟩, ⟨78, true, (43123/250000)⟩, ⟨479, true, (94171/1000000)⟩, ⟨279, true, (136977/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [36, 28, 73, 23, 12, 83, 59], ⟨69, true, (21317/125000)⟩⟩, ⟨.polynomial 73, [17, 82, 15, 97, 92, 49, 61], ⟨346, true, (61097/500000)⟩⟩, ⟨.polynomial 74, [18, 74, 16, 91, 89, 42, 64], ⟨578, true, (61097/500000)⟩⟩, ⟨.polynomial 75, [82, 32, 22, 80, 88, 79, 53], ⟨178, true, (41689/250000)⟩⟩, ⟨.polynomial 24, [88, 101, 12, 52, 27, 8, 70], ⟨168, true, (110729/1000000)⟩⟩, ⟨.polynomial 76, [26, 75, 37, 32, 100, 19, 65], ⟨347, true, (179139/1000000)⟩⟩, ⟨.polynomial 77, [50, 7, 98], ⟨24, true, (328217/1000000)⟩⟩, ⟨.polynomial 27, [7, 106, 47], ⟨45, true, (79551/250000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (79551/250000)⟩, ⟨24, true, (328217/1000000)⟩, ⟨347, true, (179139/1000000)⟩, ⟨168, true, (110729/1000000)⟩, ⟨178, true, (41689/250000)⟩, ⟨578, true, (61097/500000)⟩, ⟨346, true, (61097/500000)⟩, ⟨69, true, (21317/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [104, 98, 26], ⟨235, true, (322977/1000000)⟩⟩, ⟨.polynomial 29, [105, 29, 90], ⟨239, true, (322977/1000000)⟩⟩, ⟨.polynomial 31, [99, 17, 82], ⟨259, true, (322977/1000000)⟩⟩, ⟨.polynomial 78, [14, 13, 6], ⟨128, true, (20447/62500)⟩⟩, ⟨.polynomial 32, [6, 92, 18], ⟨349, true, (36631/100000)⟩⟩, ⟨.polynomial 33, [26, 93, 85], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 79, [10, 61, 84], ⟨189, true, (15113/40000)⟩⟩, ⟨.polynomial 80, [88, 64], ⟨59, true, (116181/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (116181/1000000)⟩, ⟨189, true, (15113/40000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (36631/100000)⟩, ⟨128, true, (20447/62500)⟩, ⟨259, true, (322977/1000000)⟩, ⟨239, true, (322977/1000000)⟩, ⟨235, true, (322977/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [42], ⟨134, false, (695931/1000000)⟩⟩, ⟨.polynomial 38, [28], ⟨135, false, (174257/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 110, 19, 62, 55, 112, 103], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [87, 108, 118, 64, 120, 10], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 109, 119, 65, 37, 36, 99], ⟨478, true, (112841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 23, 118, 65, 13, 54, 100], ⟨456, true, (86391/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 24, 119, 66, 31, 115, 37], ⟨146, true, (47919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 25, 120, 67, 23, 55, 2], ⟨467, true, (141567/1000000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (141567/1000000)⟩, ⟨146, true, (47919/250000)⟩, ⟨456, true, (86391/500000)⟩, ⟨478, true, (112841/1000000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨467, true, (141567/1000000)⟩, ⟨146, true, (47919/250000)⟩, ⟨456, true, (86391/500000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨189, true, (15113/40000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (36631/100000)⟩, ⟨128, true, (20447/62500)⟩, ⟨259, true, (322977/1000000)⟩, ⟨239, true, (322977/1000000)⟩, ⟨24, true, (328217/1000000)⟩, ⟨347, true, (179139/1000000)⟩, ⟨168, true, (110729/1000000)⟩, ⟨178, true, (41689/250000)⟩, ⟨578, true, (61097/500000)⟩, ⟨346, true, (61097/500000)⟩, ⟨69, true, (21317/125000)⟩, ⟨47, true, (21427/200000)⟩, ⟨268, true, (1/10)⟩, ⟨78, true, (43123/250000)⟩, ⟨479, true, (94171/1000000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (30667/250000)⟩, ⟨345, true, (25743/200000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (4349/31250)⟩, ⟨356, true, (136977/1000000)⟩, ⟨689, true, (62781/200000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (175433/500000)⟩, ⟨139, true, (13863/40000)⟩, ⟨137, true, (312647/1000000)⟩, ⟨247, true, (312993/1000000)⟩, ⟨245, true, (344623/1000000)⟩, ⟨56, true, (31389/100000)⟩, ⟨25, true, (352847/1000000)⟩, ⟨17, true, (48787/500000)⟩, ⟨137, false, (597/1000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 33, 35, 39, 40, 42, 48, 50, 51, 52, 53, 56, 57, 60, 63, 65, 66, 70, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 31, 39, 91, 89, 35, 66], ⟨169, true, (18381/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 5, 89, 92, 42, 37, 18], ⟨167, true, (71751/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 20, 25, 92, 91, 68, 10], ⟨179, true, (123221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 5, 84, 86, 96, 30, 29], ⟨16, true, (49517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 6, 85, 87, 86, 16], ⟨269, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 29, 30, 42, 90, 81, 39], ⟨378, true, (185083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 38, 1, 28, 44, 76, 75], ⟨456, true, (36623/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 8, 81, 26, 101, 21, 100], ⟨26, true, (7777/62500)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (7777/62500)⟩, ⟨456, true, (36623/200000)⟩, ⟨378, true, (185083/1000000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (49517/500000)⟩, ⟨179, true, (123221/1000000)⟩, ⟨167, true, (71751/500000)⟩, ⟨169, true, (18381/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 75, 44, 11, 102, 48, 101], ⟨27, true, (93121/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [14, 76, 45, 12, 85, 79, 38], ⟨478, true, (283/2500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [52, 8, 83, 84, 86, 39, 0], ⟨468, true, (116149/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 10, 83, 85, 86, 20], ⟨356, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [62, 11, 84, 86, 17, 78], ⟨156, false, (623883/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [62, 74, 84, 7, 26, 91], ⟨279, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [61, 11, 38, 82, 20, 64], ⟨137, false, (72639/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 12, 39, 83, 4, 31, 47], ⟨678, true, (144717/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (144717/1000000)⟩, ⟨137, false, (72639/125000)⟩, ⟨279, true, (13707/100000)⟩, ⟨156, false, (623883/1000000)⟩, ⟨356, true, (13707/100000)⟩, ⟨468, true, (116149/1000000)⟩, ⟨478, true, (283/2500)⟩, ⟨27, true, (93121/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [59, 78, 40, 16, 43, 12, 105], ⟨17, true, (983/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 15, 82, 84, 87, 46, 6], ⟨478, true, (115591/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 35, 36, 85, 57, 14, 106], ⟨67, true, (34441/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [64, 80, 16, 36, 52, 89, 88], ⟨457, true, (15181/125000)⟩⟩, ⟨.polynomial 40, [11, 110, 100], ⟨25, true, (186121/500000)⟩⟩, ⟨.polynomial 42, [112, 2, 94], ⟨37, true, (80941/250000)⟩⟩, ⟨.polynomial 43, [113, 110, 26], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 45, [113, 4, 88], ⟨56, true, (80941/250000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (80941/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (80941/250000)⟩, ⟨25, true, (186121/500000)⟩, ⟨457, true, (15181/125000)⟩, ⟨67, true, (34441/250000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨17, true, (983/10000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨56, true, (80941/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (80941/250000)⟩, ⟨25, true, (186121/500000)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨17, true, (983/10000)⟩, ⟨678, true, (144717/1000000)⟩, ⟨137, false, (72639/125000)⟩, ⟨279, true, (13707/100000)⟩, ⟨356, true, (13707/100000)⟩, ⟨27, true, (93121/500000)⟩, ⟨26, true, (7777/62500)⟩, ⟨456, true, (36623/200000)⟩, ⟨378, true, (185083/1000000)⟩, ⟨269, true, (13707/100000)⟩, ⟨179, true, (123221/1000000)⟩, ⟨167, true, (71751/500000)⟩, ⟨169, true, (18381/100000)⟩, ⟨467, true, (141567/1000000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨349, true, (36631/100000)⟩, ⟨128, true, (20447/62500)⟩, ⟨347, true, (179139/1000000)⟩, ⟨168, true, (110729/1000000)⟩, ⟨178, true, (41689/250000)⟩, ⟨69, true, (21317/125000)⟩, ⟨47, true, (21427/200000)⟩, ⟨479, true, (94171/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (25743/200000)⟩, ⟨248, true, (4349/31250)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 34, 35, 39, 40, 41, 44, 45, 48, 50, 52, 54, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [78, 72, 10], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 47, [79, 16, 64], ⟨239, true, (32307/100000)⟩⟩, ⟨.polynomial 48, [76, 74, 15], ⟨245, true, (73823/200000)⟩⟩, ⟨.polynomial 49, [77, 73, 22], ⟨247, true, (327567/1000000)⟩⟩, ⟨.polynomial 50, [75, 13, 58], ⟨259, true, (32307/100000)⟩⟩, ⟨.polynomial 52, [25, 67, 59], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 53, [71, 70, 23], ⟨137, true, (164751/500000)⟩⟩, ⟨.polynomial 54, [72, 28, 35], ⟨138, true, (325177/1000000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (325177/1000000)⟩, ⟨137, true, (164751/500000)⟩, ⟨359, true, (32307/100000)⟩, ⟨259, true, (32307/100000)⟩, ⟨247, true, (327567/1000000)⟩, ⟨245, true, (73823/200000)⟩, ⟨239, true, (32307/100000)⟩, ⟨235, true, (32307/100000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [73, 71, 26], ⟨139, true, (36981/100000)⟩⟩, ⟨.polynomial 56, [23, 71, 61], ⟨389, true, (371083/1000000)⟩⟩, ⟨.polynomial 57, [14, 69, 68], ⟨145, true, (38431/125000)⟩⟩, ⟨.polynomial 58, [70, 43, 27], ⟨149, true, (38799/125000)⟩⟩, ⟨.polynomial 81, [70, 68, 29], ⟨156, true, (164751/500000)⟩⟩, ⟨.polynomial 82, [42, 29, 65], ⟨189, true, (382977/1000000)⟩⟩, ⟨.polynomial 59, [21, 67, 66], ⟨689, true, (330717/1000000)⟩⟩, ⟨.polynomial 1, [100, 48, 99, 98, 65], ⟨13, true, (108109/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨689, true, (330717/1000000)⟩, ⟨189, true, (382977/1000000)⟩, ⟨156, true, (164751/500000)⟩, ⟨149, true, (38799/125000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (371083/1000000)⟩, ⟨139, true, (36981/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [92, 89, 14, 51, 58], ⟨234, true, (31233/250000)⟩⟩, ⟨.polynomial 3, [91, 12, 90, 89, 62], ⟨269, true, (137083/1000000)⟩⟩, ⟨.polynomial 61, [52, 10, 85, 84, 41], ⟨358, true, (38221/250000)⟩⟩, ⟨.polynomial 4, [85, 82, 13, 84, 60], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 63, [3, 81, 17, 87, 56], ⟨248, true, (150151/1000000)⟩⟩, ⟨.polynomial 6, [89, 82, 88, 10, 57], ⟨148, true, (222429/1000000)⟩⟩, ⟨.polynomial 64, [89, 82, 47, 83, 58], ⟨489, true, (69797/500000)⟩⟩, ⟨.polynomial 7, [106, 94, 104, 22, 73], ⟨357, true, (137083/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (137083/1000000)⟩, ⟨489, true, (69797/500000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (150151/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (38221/250000)⟩, ⟨269, true, (137083/1000000)⟩, ⟨234, true, (31233/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [90, 85, 5, 13, 61], ⟨345, true, (66449/500000)⟩⟩, ⟨.polynomial 67, [6, 85, 19, 86, 61], ⟨589, true, (36163/250000)⟩⟩, ⟨.polynomial 8, [110, 14, 106, 101, 69], ⟨14, true, (123733/1000000)⟩⟩, ⟨.polynomial 83, [111, 13, 107, 53, 70], ⟨18, true, (119577/1000000)⟩⟩, ⟨.polynomial 9, [12, 85, 108, 94, 69], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 14, [27, 81, 98, 91, 69], ⟨279, true, (137083/1000000)⟩⟩, ⟨.polynomial 68, [103, 82, 0, 7, 72], ⟨479, true, (23867/250000)⟩⟩, ⟨.polynomial 84, [10, 61, 8, 43, 104, 110, 73], ⟨46, true, (30667/250000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (30667/250000)⟩, ⟨479, true, (23867/250000)⟩, ⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (119577/1000000)⟩, ⟨14, true, (123733/1000000)⟩, ⟨589, true, (36163/250000)⟩, ⟨345, true, (66449/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [93, 34, 13, 63, 99, 113, 68], ⟨78, true, (18019/100000)⟩⟩, ⟨.polynomial 17, [18, 30, 7, 107, 88, 12, 77], ⟨568, true, (202417/1000000)⟩⟩, ⟨.polynomial 70, [100, 46, 5, 112, 18, 106, 82], ⟨126, true, (24293/200000)⟩⟩, ⟨.polynomial 71, [96, 113, 16, 109, 102, 107, 71], ⟨268, true, (51497/500000)⟩⟩, ⟨.polynomial 72, [36, 27, 91, 20, 60, 101, 58], ⟨69, true, (92219/500000)⟩⟩, ⟨.polynomial 73, [16, 100, 14, 115, 110, 58, 79], ⟨346, true, (15863/125000)⟩⟩, ⟨.polynomial 85, [121, 97, 9, 65, 22, 42, 60], ⟨47, true, (111373/1000000)⟩⟩, ⟨.polynomial 74, [18, 93, 16, 110, 108, 43, 83], ⟨578, true, (15863/125000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (15863/125000)⟩, ⟨47, true, (111373/1000000)⟩, ⟨346, true, (15863/125000)⟩, ⟨69, true, (92219/500000)⟩, ⟨268, true, (51497/500000)⟩, ⟨126, true, (24293/200000)⟩, ⟨568, true, (202417/1000000)⟩, ⟨78, true, (18019/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [101, 33, 21, 99, 107, 98, 76], ⟨178, true, (21859/125000)⟩⟩, ⟨.polynomial 24, [107, 120, 12, 62, 25, 7, 89], ⟨168, true, (113583/1000000)⟩⟩, ⟨.polynomial 76, [25, 94, 38, 32, 119, 19, 84], ⟨347, true, (196373/1000000)⟩⟩, ⟨.polynomial 77, [55, 11, 117], ⟨24, true, (3401/10000)⟩⟩, ⟨.polynomial 86, [126, 12, 6], ⟨34, true, (85643/250000)⟩⟩, ⟨.polynomial 28, [123, 117, 25], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 29, [124, 28, 109], ⟨239, true, (323083/1000000)⟩⟩, ⟨.polynomial 31, [118, 17, 101], ⟨259, true, (323083/1000000)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (323083/1000000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨34, true, (85643/250000)⟩, ⟨24, true, (3401/10000)⟩, ⟨347, true, (196373/1000000)⟩, ⟨168, true, (113583/1000000)⟩, ⟨178, true, (21859/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨259, true, (323083/1000000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨34, true, (85643/250000)⟩, ⟨24, true, (3401/10000)⟩, ⟨347, true, (196373/1000000)⟩, ⟨168, true, (113583/1000000)⟩, ⟨178, true, (21859/125000)⟩, ⟨578, true, (15863/125000)⟩, ⟨47, true, (111373/1000000)⟩, ⟨346, true, (15863/125000)⟩, ⟨69, true, (92219/500000)⟩, ⟨268, true, (51497/500000)⟩, ⟨126, true, (24293/200000)⟩, ⟨78, true, (18019/100000)⟩, ⟨46, true, (30667/250000)⟩, ⟨479, true, (23867/250000)⟩, ⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (119577/1000000)⟩, ⟨14, true, (123733/1000000)⟩, ⟨345, true, (66449/500000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (150151/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨689, true, (330717/1000000)⟩, ⟨156, true, (164751/500000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (371083/1000000)⟩, ⟨139, true, (36981/100000)⟩, ⟨137, true, (164751/500000)⟩, ⟨247, true, (327567/1000000)⟩, ⟨245, true, (73823/200000)⟩, ⟨56, true, (80941/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (186121/500000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨17, true, (983/10000)⟩, ⟨678, true, (144717/1000000)⟩, ⟨137, false, (72639/125000)⟩, ⟨27, true, (93121/500000)⟩, ⟨26, true, (7777/62500)⟩, ⟨456, true, (36623/200000)⟩, ⟨179, true, (123221/1000000)⟩, ⟨467, true, (141567/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 33, 35, 37, 38, 39, 41, 44, 45, 48, 49, 51, 53, 54, 55, 56, 59, 60, 61, 64, 67, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [13, 12, 6], ⟨128, true, (169021/500000)⟩⟩, ⟨.polynomial 87, [82, 13, 40], ⟨278, true, (340711/1000000)⟩⟩, ⟨.polynomial 32, [7, 75, 18], ⟨349, true, (384841/1000000)⟩⟩, ⟨.polynomial 33, [25, 76, 68], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 88, [49, 20, 68], ⟨469, true, (66007/200000)⟩⟩, ⟨.polynomial 79, [12, 49, 68], ⟨189, true, (391093/1000000)⟩⟩, ⟨.polynomial 89, [24], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 37, [35], ⟨134, false, (86569/125000)⟩⟩]
def state26 : List Endpoint := [⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨189, true, (391093/1000000)⟩, ⟨469, true, (66007/200000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (384841/1000000)⟩, ⟨278, true, (340711/1000000)⟩, ⟨128, true, (169021/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [29], ⟨135, false, (433551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 94, 24, 51, 44, 96, 87], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 92, 102, 51, 104, 12], ⟨357, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 23, 101, 53, 31, 97, 34], ⟨146, true, (48413/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 24, 102, 54, 21, 44, 49], ⟨467, true, (9201/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 38, 47, 106, 104, 43, 81], ⟨169, true, (195249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 4, 104, 107, 52, 45, 21], ⟨167, true, (37007/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 23, 29, 107, 106, 83, 9], ⟨179, true, (124629/1000000)⟩⟩]
def state27 : List Endpoint := [⟨179, true, (124629/1000000)⟩, ⟨167, true, (37007/250000)⟩, ⟨169, true, (195249/1000000)⟩, ⟨467, true, (9201/62500)⟩, ⟨146, true, (48413/250000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (433551/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 59, 99, 101, 111, 36, 34], ⟨16, true, (49589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [73, 60, 100, 102, 101, 17], ⟨269, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 13, 0, 103, 105, 96, 47], ⟨368, true, (24501/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 35, 36, 51, 106, 97, 48], ⟨378, true, (98463/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 46, 2, 32, 53, 92, 91], ⟨456, true, (197183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 84, 38, 19, 54, 93, 92], ⟨457, true, (122297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 10, 98, 32, 118, 26, 117], ⟨26, true, (63091/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 50, 99, 48, 70, 73], ⟨456, false, (411407/1000000)⟩⟩]
def state28 : List Endpoint := [⟨456, false, (411407/1000000)⟩, ⟨26, true, (63091/500000)⟩, ⟨457, true, (122297/1000000)⟩, ⟨456, true, (197183/1000000)⟩, ⟨378, true, (98463/500000)⟩, ⟨368, true, (24501/200000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (49589/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨456, false, (411407/1000000)⟩, ⟨26, true, (63091/500000)⟩, ⟨457, true, (122297/1000000)⟩, ⟨456, true, (197183/1000000)⟩, ⟨378, true, (98463/500000)⟩, ⟨368, true, (24501/200000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (49589/500000)⟩, ⟨179, true, (124629/1000000)⟩, ⟨167, true, (37007/250000)⟩, ⟨169, true, (195249/1000000)⟩, ⟨467, true, (9201/62500)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433551/500000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (384841/1000000)⟩, ⟨128, true, (169021/500000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨34, true, (85643/250000)⟩, ⟨347, true, (196373/1000000)⟩, ⟨168, true, (113583/1000000)⟩, ⟨178, true, (21859/125000)⟩, ⟨578, true, (15863/125000)⟩, ⟨47, true, (111373/1000000)⟩, ⟨69, true, (92219/500000)⟩, ⟨479, true, (23867/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (119577/1000000)⟩, ⟨345, true, (66449/500000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (150151/1000000)⟩, ⟨689, true, (330717/1000000)⟩, ⟨137, true, (164751/500000)⟩, ⟨56, true, (80941/250000)⟩, ⟨25, true, (186121/500000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨137, false, (72639/125000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 20, 21, 23, 25, 27, 29, 30, 31, 32, 33, 35, 40, 42, 43, 45, 47, 48, 50, 55, 58, 60, 61, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 61, 34, 12, 88, 36, 87], ⟨27, true, (199113/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [39, 10, 68, 69, 71, 32, 38], ⟨468, true, (7333/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 12, 68, 70, 71, 18], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [47, 58, 68, 7, 18, 32, 86], ⟨17, true, (49309/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 59, 69, 8, 23, 76], ⟨279, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [47, 13, 32, 67, 19, 50], ⟨137, false, (577271/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [48, 14, 33, 68, 4, 28, 39], ⟨678, true, (149477/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 30, 31, 68, 42, 14, 89], ⟨67, true, (142013/1000000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (142013/1000000)⟩, ⟨678, true, (149477/1000000)⟩, ⟨137, false, (577271/1000000)⟩, ⟨279, true, (27417/200000)⟩, ⟨17, true, (49309/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨468, true, (7333/62500)⟩, ⟨27, true, (199113/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [7, 92, 82], ⟨25, true, (385113/1000000)⟩⟩, ⟨.polynomial 42, [94, 1, 76], ⟨37, true, (328013/1000000)⟩⟩, ⟨.polynomial 44, [35, 94, 12], ⟨45, true, (32667/100000)⟩⟩, ⟨.polynomial 45, [95, 3, 70], ⟨56, true, (328013/1000000)⟩⟩, ⟨.polynomial 47, [93, 18, 78], ⟨239, true, (64617/200000)⟩⟩, ⟨.polynomial 48, [90, 88, 16], ⟨245, true, (383183/1000000)⟩⟩, ⟨.polynomial 49, [91, 87, 25], ⟨247, true, (10413/31250)⟩⟩, ⟨.polynomial 52, [27, 80, 72], ⟨359, true, (64617/200000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (64617/200000)⟩, ⟨247, true, (10413/31250)⟩, ⟨245, true, (383183/1000000)⟩, ⟨239, true, (64617/200000)⟩, ⟨56, true, (328013/1000000)⟩, ⟨45, true, (32667/100000)⟩, ⟨37, true, (328013/1000000)⟩, ⟨25, true, (385113/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [84, 83, 25], ⟨137, true, (83507/250000)⟩⟩, ⟨.polynomial 54, [85, 22, 39], ⟨138, true, (5142/15625)⟩⟩, ⟨.polynomial 55, [86, 84, 28], ⟨139, true, (381249/1000000)⟩⟩, ⟨.polynomial 56, [23, 84, 74], ⟨389, true, (191463/500000)⟩⟩, ⟨.polynomial 57, [22, 82, 81], ⟨145, true, (308297/1000000)⟩⟩, ⟨.polynomial 58, [83, 48, 29], ⟨149, true, (313097/1000000)⟩⟩, ⟨.polynomial 90, [33, 49, 78], ⟨469, true, (83921/250000)⟩⟩, ⟨.polynomial 81, [84, 82, 32], ⟨156, true, (83507/250000)⟩⟩]
def state31 : List Endpoint := [⟨156, true, (83507/250000)⟩, ⟨469, true, (83921/250000)⟩, ⟨149, true, (313097/1000000)⟩, ⟨145, true, (308297/1000000)⟩, ⟨389, true, (191463/500000)⟩, ⟨139, true, (381249/1000000)⟩, ⟨138, true, (5142/15625)⟩, ⟨137, true, (83507/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 82, [47, 32, 79], ⟨189, true, (392501/1000000)⟩⟩, ⟨.polynomial 59, [18, 81, 80], ⟨689, true, (335477/1000000)⟩⟩, ⟨.polynomial 60, [105, 102, 13, 58, 72], ⟨234, true, (128983/1000000)⟩⟩, ⟨.polynomial 61, [57, 9, 97, 96, 41], ⟨358, true, (31269/200000)⟩⟩, ⟨.polynomial 62, [48, 92, 17, 98, 68], ⟨48, true, (203397/1000000)⟩⟩, ⟨.polynomial 63, [2, 93, 15, 99, 69], ⟨248, true, (77829/500000)⟩⟩, ⟨.polynomial 6, [101, 94, 100, 9, 70], ⟨148, true, (222687/1000000)⟩⟩, ⟨.polynomial 64, [101, 94, 48, 95, 71], ⟨489, true, (72613/500000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (72613/500000)⟩, ⟨148, true, (222687/1000000)⟩, ⟨248, true, (77829/500000)⟩, ⟨48, true, (203397/1000000)⟩, ⟨358, true, (31269/200000)⟩, ⟨234, true, (128983/1000000)⟩, ⟨689, true, (335477/1000000)⟩, ⟨189, true, (392501/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [101, 96, 4, 11, 73], ⟨345, true, (33581/250000)⟩⟩, ⟨.polynomial 67, [5, 96, 17, 97, 73], ⟨589, true, (145709/1000000)⟩⟩, ⟨.polynomial 8, [121, 12, 117, 112, 81], ⟨14, true, (124189/1000000)⟩⟩, ⟨.polynomial 83, [122, 10, 118, 53, 82], ⟨18, true, (24603/200000)⟩⟩, ⟨.polynomial 91, [113, 94, 111, 13, 36], ⟨269, true, (138951/1000000)⟩⟩, ⟨.polynomial 68, [113, 92, 32, 5, 83], ⟨479, true, (1927/20000)⟩⟩, ⟨.polynomial 84, [8, 64, 6, 39, 114, 120, 84], ⟨46, true, (63649/500000)⟩⟩, ⟨.polynomial 69, [103, 29, 11, 64, 109, 123, 79], ⟨78, true, (92429/500000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (92429/500000)⟩, ⟨46, true, (63649/500000)⟩, ⟨479, true, (1927/20000)⟩, ⟨269, true, (138951/1000000)⟩, ⟨18, true, (24603/200000)⟩, ⟨14, true, (124189/1000000)⟩, ⟨589, true, (145709/1000000)⟩, ⟨345, true, (33581/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨78, true, (92429/500000)⟩, ⟨46, true, (63649/500000)⟩, ⟨479, true, (1927/20000)⟩, ⟨269, true, (138951/1000000)⟩, ⟨18, true, (24603/200000)⟩, ⟨14, true, (124189/1000000)⟩, ⟨589, true, (145709/1000000)⟩, ⟨345, true, (33581/250000)⟩, ⟨489, true, (72613/500000)⟩, ⟨148, true, (222687/1000000)⟩, ⟨248, true, (77829/500000)⟩, ⟨48, true, (203397/1000000)⟩, ⟨358, true, (31269/200000)⟩, ⟨234, true, (128983/1000000)⟩, ⟨689, true, (335477/1000000)⟩, ⟨156, true, (83507/250000)⟩, ⟨145, true, (308297/1000000)⟩, ⟨389, true, (191463/500000)⟩, ⟨139, true, (381249/1000000)⟩, ⟨137, true, (83507/250000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (10413/31250)⟩, ⟨245, true, (383183/1000000)⟩, ⟨56, true, (328013/1000000)⟩, ⟨25, true, (385113/1000000)⟩, ⟨678, true, (149477/1000000)⟩, ⟨137, false, (577271/1000000)⟩, ⟨279, true, (27417/200000)⟩, ⟨17, true, (49309/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (199113/1000000)⟩, ⟨26, true, (63091/500000)⟩, ⟨457, true, (122297/1000000)⟩, ⟨456, true, (197183/1000000)⟩, ⟨368, true, (24501/200000)⟩, ⟨179, true, (124629/1000000)⟩, ⟨467, true, (9201/62500)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433551/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨347, true, (196373/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 23, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 39, 41, 42, 43, 45, 48, 51, 52, 53, 55, 61, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [14, 22, 6, 80, 61, 10, 51], ⟨568, true, (211671/1000000)⟩⟩, ⟨.polynomial 70, [73, 32, 42, 85, 40, 79, 56], ⟨126, true, (122851/1000000)⟩⟩, ⟨.polynomial 71, [69, 86, 14, 82, 75, 80, 45], ⟨268, true, (52023/500000)⟩⟩, ⟨.polynomial 72, [26, 21, 64, 42, 45, 74, 41], ⟨69, true, (191467/1000000)⟩⟩, ⟨.polynomial 73, [14, 73, 12, 88, 83, 38, 53], ⟨346, true, (128923/1000000)⟩⟩, ⟨.polynomial 85, [94, 70, 46, 45, 44, 37, 43], ⟨47, true, (22833/200000)⟩⟩, ⟨.polynomial 74, [16, 66, 14, 83, 81, 38, 57], ⟨578, true, (64379/500000)⟩⟩, ⟨.polynomial 75, [74, 26, 19, 72, 80, 71, 50], ⟨178, true, (177299/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (177299/1000000)⟩, ⟨578, true, (64379/500000)⟩, ⟨47, true, (22833/200000)⟩, ⟨346, true, (128923/1000000)⟩, ⟨69, true, (191467/1000000)⟩, ⟨268, true, (52023/500000)⟩, ⟨126, true, (122851/1000000)⟩, ⟨568, true, (211671/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [80, 93, 49, 42, 47, 7, 63], ⟨168, true, (22971/200000)⟩⟩, ⟨.polynomial 76, [22, 67, 30, 26, 92, 17, 58], ⟨347, true, (205489/1000000)⟩⟩, ⟨.polynomial 77, [41, 11, 90], ⟨24, true, (4331/12500)⟩⟩, ⟨.polynomial 86, [99, 12, 6], ⟨34, true, (349221/1000000)⟩⟩, ⟨.polynomial 29, [96, 15, 81], ⟨239, true, (324951/1000000)⟩⟩, ⟨.polynomial 78, [11, 10, 4], ⟨128, true, (42719/125000)⟩⟩, ⟨.polynomial 87, [90, 11, 39], ⟨278, true, (346523/1000000)⟩⟩, ⟨.polynomial 32, [5, 83, 17], ⟨349, true, (394839/1000000)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (394839/1000000)⟩, ⟨278, true, (346523/1000000)⟩, ⟨128, true, (42719/125000)⟩, ⟨239, true, (324951/1000000)⟩, ⟨34, true, (349221/1000000)⟩, ⟨24, true, (4331/12500)⟩, ⟨347, true, (205489/1000000)⟩, ⟨168, true, (22971/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [52, 18, 75], ⟨469, true, (168283/500000)⟩⟩, ⟨.polynomial 79, [9, 52, 75], ⟨189, true, (24683/62500)⟩⟩, ⟨.polynomial 37, [34], ⟨134, false, (691703/1000000)⟩⟩, ⟨.polynomial 38, [26], ⟨135, false, (216419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 97, 107, 50, 31, 30, 87], ⟨478, true, (29081/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 18, 106, 52, 26, 102, 30], ⟨146, true, (194291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 19, 107, 53, 16, 43, 1], ⟨467, true, (150031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 52, 46, 111, 109, 41, 86], ⟨169, true, (25109/125000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (25109/125000)⟩, ⟨467, true, (150031/1000000)⟩, ⟨146, true, (194291/1000000)⟩, ⟨478, true, (29081/250000)⟩, ⟨135, false, (216419/250000)⟩, ⟨134, false, (691703/1000000)⟩, ⟨189, true, (24683/62500)⟩, ⟨469, true, (168283/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 58, 109, 112, 52, 43, 16], ⟨167, true, (149367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 18, 25, 112, 111, 88, 7], ⟨179, true, (25007/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [78, 59, 104, 106, 116, 31, 67], ⟨16, true, (2481/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 10, 30, 107, 109, 100, 44], ⟨368, true, (61881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 30, 55, 49, 110, 101, 45], ⟨378, true, (10161/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [78, 43, 32, 26, 51, 96, 95], ⟨456, true, (204067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 88, 57, 15, 52, 97, 96], ⟨457, true, (123789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 102, 26, 122, 20, 121], ⟨26, true, (3177/25000)⟩⟩]
def state37 : List Endpoint := [⟨26, true, (3177/25000)⟩, ⟨457, true, (123789/1000000)⟩, ⟨456, true, (204067/1000000)⟩, ⟨378, true, (10161/50000)⟩, ⟨368, true, (61881/500000)⟩, ⟨16, true, (2481/25000)⟩, ⟨179, true, (25007/200000)⟩, ⟨167, true, (149367/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨26, true, (3177/25000)⟩, ⟨457, true, (123789/1000000)⟩, ⟨456, true, (204067/1000000)⟩, ⟨378, true, (10161/50000)⟩, ⟨368, true, (61881/500000)⟩, ⟨16, true, (2481/25000)⟩, ⟨179, true, (25007/200000)⟩, ⟨167, true, (149367/1000000)⟩, ⟨169, true, (25109/125000)⟩, ⟨467, true, (150031/1000000)⟩, ⟨478, true, (29081/250000)⟩, ⟨135, false, (216419/250000)⟩, ⟨134, false, (691703/1000000)⟩, ⟨349, true, (394839/1000000)⟩, ⟨128, true, (42719/125000)⟩, ⟨239, true, (324951/1000000)⟩, ⟨34, true, (349221/1000000)⟩, ⟨347, true, (205489/1000000)⟩, ⟨168, true, (22971/200000)⟩, ⟨178, true, (177299/1000000)⟩, ⟨578, true, (64379/500000)⟩, ⟨47, true, (22833/200000)⟩, ⟨69, true, (191467/1000000)⟩, ⟨479, true, (1927/20000)⟩, ⟨18, true, (24603/200000)⟩, ⟨345, true, (33581/250000)⟩, ⟨148, true, (222687/1000000)⟩, ⟨248, true, (77829/500000)⟩, ⟨689, true, (335477/1000000)⟩, ⟨156, true, (83507/250000)⟩, ⟨137, true, (83507/250000)⟩, ⟨359, true, (64617/200000)⟩, ⟨56, true, (328013/1000000)⟩, ⟨25, true, (385113/1000000)⟩, ⟨137, false, (577271/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 18, 19, 20, 22, 23, 24, 25, 26, 28, 34, 36, 39, 41, 42, 46, 47, 51, 52, 55, 56, 58, 61, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 29, 68, 35, 40, 43], ⟨456, false, (409727/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 62, 31, 37, 89, 34, 88], ⟨27, true, (102857/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [36, 9, 69, 70, 72, 28, 12], ⟨468, true, (2353/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [47, 58, 68, 6, 40, 27, 86], ⟨17, true, (49541/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 59, 69, 7, 19, 76], ⟨279, true, (17167/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 11, 28, 67, 2, 23, 33], ⟨678, true, (151109/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 25, 26, 67, 38, 11, 88], ⟨67, true, (143601/1000000)⟩⟩, ⟨.polynomial 40, [5, 91, 81], ⟨25, true, (195857/500000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (195857/500000)⟩, ⟨67, true, (143601/1000000)⟩, ⟨678, true, (151109/1000000)⟩, ⟨279, true, (17167/125000)⟩, ⟨17, true, (49541/500000)⟩, ⟨468, true, (2353/20000)⟩, ⟨27, true, (102857/500000)⟩, ⟨456, false, (409727/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [93, 1, 75], ⟨37, true, (329601/1000000)⟩⟩, ⟨.polynomial 44, [30, 93, 10], ⟨45, true, (165477/500000)⟩⟩, ⟨.polynomial 45, [94, 3, 69], ⟨56, true, (329601/1000000)⟩⟩, ⟨.polynomial 48, [88, 86, 13], ⟨245, true, (390067/1000000)⟩⟩, ⟨.polynomial 49, [89, 85, 21], ⟨247, true, (336031/1000000)⟩⟩, ⟨.polynomial 53, [81, 80, 20], ⟨137, true, (335367/1000000)⟩⟩, ⟨.polynomial 54, [82, 18, 32], ⟨138, true, (331617/1000000)⟩⟩, ⟨.polynomial 55, [83, 81, 23], ⟨139, true, (48359/125000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (48359/125000)⟩, ⟨138, true, (331617/1000000)⟩, ⟨137, true, (335367/1000000)⟩, ⟨247, true, (336031/1000000)⟩, ⟨245, true, (390067/1000000)⟩, ⟨56, true, (329601/1000000)⟩, ⟨45, true, (165477/500000)⟩, ⟨37, true, (329601/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [19, 81, 71], ⟨389, true, (19461/50000)⟩⟩, ⟨.polynomial 57, [18, 79, 78], ⟨145, true, (309789/1000000)⟩⟩, ⟨.polynomial 58, [80, 41, 24], ⟨149, true, (62877/200000)⟩⟩, ⟨.polynomial 90, [28, 42, 75], ⟨469, true, (339381/1000000)⟩⟩, ⟨.polynomial 81, [81, 79, 27], ⟨156, true, (335367/1000000)⟩⟩, ⟨.polynomial 82, [40, 27, 76], ⟨189, true, (197667/500000)⟩⟩, ⟨.polynomial 59, [16, 78, 77], ⟨689, true, (337109/1000000)⟩⟩, ⟨.polynomial 60, [102, 99, 38, 50, 69], ⟨234, true, (26269/200000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (26269/200000)⟩, ⟨689, true, (337109/1000000)⟩, ⟨189, true, (197667/500000)⟩, ⟨156, true, (335367/1000000)⟩, ⟨469, true, (339381/1000000)⟩, ⟨149, true, (62877/200000)⟩, ⟨145, true, (309789/1000000)⟩, ⟨389, true, (19461/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [49, 9, 94, 93, 36], ⟨358, true, (78853/500000)⟩⟩, ⟨.polynomial 62, [41, 89, 15, 95, 65], ⟨48, true, (206719/1000000)⟩⟩, ⟨.polynomial 63, [2, 90, 14, 96, 66], ⟨248, true, (39617/250000)⟩⟩, ⟨.polynomial 6, [98, 91, 97, 9, 67], ⟨148, true, (223141/1000000)⟩⟩, ⟨.polynomial 64, [98, 91, 41, 92, 68], ⟨489, true, (18533/125000)⟩⟩, ⟨.polynomial 66, [98, 93, 4, 11, 70], ⟨345, true, (2111/15625)⟩⟩, ⟨.polynomial 67, [5, 93, 61, 94, 70], ⟨589, true, (73061/500000)⟩⟩, ⟨.polynomial 8, [118, 12, 114, 109, 78], ⟨14, true, (24881/200000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (24881/200000)⟩, ⟨589, true, (73061/500000)⟩, ⟨345, true, (2111/15625)⟩, ⟨489, true, (18533/125000)⟩, ⟨148, true, (223141/1000000)⟩, ⟨248, true, (39617/250000)⟩, ⟨48, true, (206719/1000000)⟩, ⟨358, true, (78853/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 83, [119, 10, 115, 46, 79], ⟨18, true, (31029/250000)⟩⟩, ⟨.polynomial 91, [110, 91, 108, 13, 32], ⟨269, true, (3509/25000)⟩⟩, ⟨.polynomial 68, [110, 89, 29, 5, 80], ⟨479, true, (96867/1000000)⟩⟩, ⟨.polynomial 84, [8, 57, 6, 35, 111, 117, 81], ⟨46, true, (129749/1000000)⟩⟩, ⟨.polynomial 69, [100, 27, 11, 57, 106, 120, 76], ⟨78, true, (7491/40000)⟩⟩, ⟨.polynomial 17, [14, 25, 6, 114, 95, 10, 85], ⟨568, true, (21597/100000)⟩⟩, ⟨.polynomial 70, [107, 38, 76, 119, 75, 113, 90], ⟨126, true, (61781/500000)⟩⟩, ⟨.polynomial 71, [103, 120, 14, 116, 109, 114, 79], ⟨268, true, (104459/1000000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (104459/1000000)⟩, ⟨126, true, (61781/500000)⟩, ⟨568, true, (21597/100000)⟩, ⟨78, true, (7491/40000)⟩, ⟨46, true, (129749/1000000)⟩, ⟨479, true, (96867/1000000)⟩, ⟨269, true, (3509/25000)⟩, ⟨18, true, (31029/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨268, true, (104459/1000000)⟩, ⟨126, true, (61781/500000)⟩, ⟨568, true, (21597/100000)⟩, ⟨78, true, (7491/40000)⟩, ⟨46, true, (129749/1000000)⟩, ⟨479, true, (96867/1000000)⟩, ⟨269, true, (3509/25000)⟩, ⟨18, true, (31029/250000)⟩, ⟨14, true, (24881/200000)⟩, ⟨345, true, (2111/15625)⟩, ⟨489, true, (18533/125000)⟩, ⟨148, true, (223141/1000000)⟩, ⟨248, true, (39617/250000)⟩, ⟨48, true, (206719/1000000)⟩, ⟨358, true, (78853/500000)⟩, ⟨234, true, (26269/200000)⟩, ⟨689, true, (337109/1000000)⟩, ⟨156, true, (335367/1000000)⟩, ⟨145, true, (309789/1000000)⟩, ⟨389, true, (19461/50000)⟩, ⟨139, true, (48359/125000)⟩, ⟨137, true, (335367/1000000)⟩, ⟨247, true, (336031/1000000)⟩, ⟨245, true, (390067/1000000)⟩, ⟨56, true, (329601/1000000)⟩, ⟨25, true, (195857/500000)⟩, ⟨678, true, (151109/1000000)⟩, ⟨279, true, (17167/125000)⟩, ⟨17, true, (49541/500000)⟩, ⟨27, true, (102857/500000)⟩, ⟨26, true, (3177/25000)⟩, ⟨457, true, (123789/1000000)⟩, ⟨456, true, (204067/1000000)⟩, ⟨368, true, (61881/500000)⟩, ⟨179, true, (25007/200000)⟩, ⟨467, true, (150031/1000000)⟩, ⟨135, false, (216419/250000)⟩, ⟨347, true, (205489/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 26, 27, 28, 29, 32, 34, 35, 36, 38, 40, 41, 42, 44, 46, 49, 51, 57, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 72, [24, 20, 62, 41, 43, 72, 36], ⟨69, true, (194623/1000000)⟩⟩, ⟨.polynomial 73, [13, 71, 11, 86, 81, 34, 51], ⟨346, true, (130539/1000000)⟩⟩, ⟨.polynomial 85, [92, 68, 44, 39, 43, 33, 38], ⟨47, true, (57839/500000)⟩⟩, ⟨.polynomial 74, [15, 64, 13, 81, 79, 34, 55], ⟨578, true, (408/3125)⟩⟩, ⟨.polynomial 75, [72, 25, 18, 70, 78, 69, 48], ⟨178, true, (4453/25000)⟩⟩, ⟨.polynomial 24, [78, 91, 47, 38, 46, 7, 61], ⟨168, true, (5777/50000)⟩⟩, ⟨.polynomial 76, [21, 65, 28, 25, 90, 16, 56], ⟨347, true, (4207/20000)⟩⟩, ⟨.polynomial 77, [37, 11, 88], ⟨24, true, (349829/1000000)⟩⟩]
def state43 : List Endpoint := [⟨24, true, (349829/1000000)⟩, ⟨347, true, (4207/20000)⟩, ⟨168, true, (5777/50000)⟩, ⟨178, true, (4453/25000)⟩, ⟨578, true, (408/3125)⟩, ⟨47, true, (57839/500000)⟩, ⟨346, true, (130539/1000000)⟩, ⟨69, true, (194623/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 86, [97, 12, 6], ⟨34, true, (44161/125000)⟩⟩, ⟨.polynomial 29, [94, 15, 79], ⟨239, true, (8159/25000)⟩⟩, ⟨.polynomial 78, [11, 10, 4], ⟨128, true, (343561/1000000)⟩⟩, ⟨.polynomial 87, [88, 11, 37], ⟨278, true, (43571/125000)⟩⟩, ⟨.polynomial 32, [5, 81, 17], ⟨349, true, (400217/1000000)⟩⟩, ⟨.polynomial 88, [48, 18, 73], ⟨469, true, (169949/500000)⟩⟩, ⟨.polynomial 79, [9, 48, 73], ⟨189, true, (79231/200000)⟩⟩, ⟨.polynomial 37, [33], ⟨134, false, (690211/1000000)⟩⟩]
def state44 : List Endpoint := [⟨134, false, (690211/1000000)⟩, ⟨189, true, (79231/200000)⟩, ⟨469, true, (169949/500000)⟩, ⟨349, true, (400217/1000000)⟩, ⟨278, true, (43571/125000)⟩, ⟨128, true, (343561/1000000)⟩, ⟨239, true, (8159/25000)⟩, ⟨34, true, (44161/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [25], ⟨135, false, (13514/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 95, 105, 46, 30, 29, 85], ⟨478, true, (117151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 18, 104, 48, 26, 100, 29], ⟨146, true, (194679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 19, 105, 49, 16, 41, 1], ⟨467, true, (75803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 59, 44, 109, 107, 40, 84], ⟨169, true, (203509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 54, 107, 110, 49, 42, 16], ⟨167, true, (15003/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 18, 25, 110, 109, 86, 7], ⟨179, true, (62583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 55, 102, 104, 114, 31, 65], ⟨16, true, (99269/1000000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (99269/1000000)⟩, ⟨179, true, (62583/500000)⟩, ⟨167, true, (15003/100000)⟩, ⟨169, true, (203509/1000000)⟩, ⟨467, true, (75803/500000)⟩, ⟨146, true, (194679/1000000)⟩, ⟨478, true, (117151/1000000)⟩, ⟨135, false, (13514/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [76, 10, 30, 105, 107, 98, 43], ⟨368, true, (12443/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 30, 52, 47, 108, 99, 44], ⟨378, true, (41313/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 42, 32, 26, 49, 94, 93], ⟨456, true, (41451/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [77, 86, 54, 15, 50, 95, 94], ⟨457, true, (3113/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 100, 26, 120, 20, 119], ⟨26, true, (25521/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 46, 101, 68, 73, 76], ⟨456, false, (10229/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 95, 51, 70, 122, 55, 121], ⟨27, true, (208827/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [80, 10, 101, 103, 105, 42, 41], ⟨468, true, (117989/1000000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (117989/1000000)⟩, ⟨27, true, (208827/1000000)⟩, ⟨456, false, (10229/25000)⟩, ⟨26, true, (25521/200000)⟩, ⟨457, true, (3113/25000)⟩, ⟨456, true, (41451/200000)⟩, ⟨378, true, (41313/200000)⟩, ⟨368, true, (12443/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (117989/1000000)⟩, ⟨27, true, (208827/1000000)⟩, ⟨456, false, (10229/25000)⟩, ⟨26, true, (25521/200000)⟩, ⟨457, true, (3113/25000)⟩, ⟨456, true, (41451/200000)⟩, ⟨378, true, (41313/200000)⟩, ⟨368, true, (12443/100000)⟩, ⟨16, true, (99269/1000000)⟩, ⟨179, true, (62583/500000)⟩, ⟨167, true, (15003/100000)⟩, ⟨169, true, (203509/1000000)⟩, ⟨467, true, (75803/500000)⟩, ⟨135, false, (13514/15625)⟩, ⟨134, false, (690211/1000000)⟩, ⟨349, true, (400217/1000000)⟩, ⟨128, true, (343561/1000000)⟩, ⟨239, true, (8159/25000)⟩, ⟨34, true, (44161/125000)⟩, ⟨347, true, (4207/20000)⟩, ⟨168, true, (5777/50000)⟩, ⟨178, true, (4453/25000)⟩, ⟨578, true, (408/3125)⟩, ⟨47, true, (57839/500000)⟩, ⟨69, true, (194623/1000000)⟩, ⟨479, true, (96867/1000000)⟩, ⟨18, true, (31029/250000)⟩, ⟨345, true, (2111/15625)⟩, ⟨248, true, (39617/250000)⟩, ⟨689, true, (337109/1000000)⟩, ⟨56, true, (329601/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 21, 22, 23, 25, 26, 27, 28, 29, 31, 37, 39, 41, 44, 48, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [41, 52, 62, 6, 34, 26, 80], ⟨17, true, (9923/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [42, 53, 63, 7, 18, 70], ⟨279, true, (68763/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 11, 27, 61, 2, 22, 31], ⟨678, true, (2373/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 24, 25, 61, 33, 11, 82], ⟨67, true, (28837/200000)⟩⟩, ⟨.polynomial 40, [5, 85, 75], ⟨25, true, (394827/1000000)⟩⟩, ⟨.polynomial 42, [87, 1, 69], ⟨37, true, (66037/200000)⟩⟩, ⟨.polynomial 44, [29, 87, 10], ⟨45, true, (166599/500000)⟩⟩, ⟨.polynomial 45, [88, 3, 63], ⟨56, true, (66037/200000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (66037/200000)⟩, ⟨45, true, (166599/500000)⟩, ⟨37, true, (66037/200000)⟩, ⟨25, true, (394827/1000000)⟩, ⟨67, true, (28837/200000)⟩, ⟨678, true, (2373/15625)⟩, ⟨279, true, (68763/500000)⟩, ⟨17, true, (9923/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [82, 80, 13], ⟨245, true, (78651/200000)⟩⟩, ⟨.polynomial 49, [83, 79, 21], ⟨247, true, (168803/500000)⟩⟩, ⟨.polynomial 53, [75, 74, 20], ⟨137, true, (33603/100000)⟩⟩, ⟨.polynomial 54, [76, 18, 31], ⟨138, true, (33297/100000)⟩⟩, ⟨.polynomial 55, [77, 75, 23], ⟨139, true, (389509/1000000)⟩⟩, ⟨.polynomial 56, [19, 75, 65], ⟨389, true, (78513/200000)⟩⟩, ⟨.polynomial 57, [18, 73, 72], ⟨145, true, (7763/25000)⟩⟩, ⟨.polynomial 58, [74, 40, 24], ⟨149, true, (315033/1000000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (315033/1000000)⟩, ⟨145, true, (7763/25000)⟩, ⟨389, true, (78513/200000)⟩, ⟨139, true, (389509/1000000)⟩, ⟨138, true, (33297/100000)⟩, ⟨137, true, (33603/100000)⟩, ⟨247, true, (168803/500000)⟩, ⟨245, true, (78651/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 90, [28, 41, 69], ⟨469, true, (341473/1000000)⟩⟩, ⟨.polynomial 81, [75, 73, 27], ⟨156, true, (33603/100000)⟩⟩, ⟨.polynomial 82, [39, 27, 70], ⟨189, true, (198143/500000)⟩⟩, ⟨.polynomial 59, [16, 72, 71], ⟨689, true, (21117/62500)⟩⟩, ⟨.polynomial 60, [96, 93, 37, 48, 63], ⟨234, true, (132641/1000000)⟩⟩, ⟨.polynomial 61, [48, 9, 88, 87, 35], ⟨358, true, (158687/1000000)⟩⟩, ⟨.polynomial 62, [40, 83, 15, 89, 59], ⟨48, true, (208637/1000000)⟩⟩, ⟨.polynomial 63, [2, 84, 14, 90, 60], ⟨248, true, (159831/1000000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (159831/1000000)⟩, ⟨48, true, (208637/1000000)⟩, ⟨358, true, (158687/1000000)⟩, ⟨234, true, (132641/1000000)⟩, ⟨689, true, (21117/62500)⟩, ⟨189, true, (198143/500000)⟩, ⟨156, true, (33603/100000)⟩, ⟨469, true, (341473/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [92, 85, 91, 9, 61], ⟨148, true, (223363/1000000)⟩⟩, ⟨.polynomial 64, [92, 85, 40, 86, 62], ⟨489, true, (149899/1000000)⟩⟩, ⟨.polynomial 66, [92, 87, 4, 11, 64], ⟨345, true, (27121/200000)⟩⟩, ⟨.polynomial 67, [5, 87, 58, 88, 64], ⟨589, true, (7321/50000)⟩⟩, ⟨.polynomial 8, [112, 12, 108, 103, 72], ⟨14, true, (24903/200000)⟩⟩, ⟨.polynomial 83, [113, 10, 109, 45, 73], ⟨18, true, (124581/1000000)⟩⟩, ⟨.polynomial 91, [104, 85, 102, 13, 32], ⟨269, true, (14103/100000)⟩⟩, ⟨.polynomial 68, [104, 83, 29, 5, 74], ⟨479, true, (24289/250000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (24289/250000)⟩, ⟨269, true, (14103/100000)⟩, ⟨18, true, (124581/1000000)⟩, ⟨14, true, (24903/200000)⟩, ⟨589, true, (7321/50000)⟩, ⟨345, true, (27121/200000)⟩, ⟨489, true, (149899/1000000)⟩, ⟨148, true, (223363/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 84, [8, 56, 6, 35, 105, 111, 75], ⟨46, true, (130949/1000000)⟩⟩, ⟨.polynomial 69, [94, 27, 11, 56, 100, 114, 70], ⟨78, true, (188603/1000000)⟩⟩, ⟨.polynomial 17, [14, 25, 6, 108, 89, 10, 79], ⟨568, true, (54501/250000)⟩⟩, ⟨.polynomial 70, [101, 38, 70, 113, 69, 107, 84], ⟨126, true, (61989/500000)⟩⟩, ⟨.polynomial 71, [97, 114, 14, 110, 103, 108, 73], ⟨268, true, (104757/1000000)⟩⟩, ⟨.polynomial 72, [29, 24, 92, 71, 73, 102, 50], ⟨69, true, (98033/500000)⟩⟩, ⟨.polynomial 73, [14, 101, 12, 116, 111, 45, 81], ⟨346, true, (65693/500000)⟩⟩, ⟨.polynomial 85, [122, 98, 74, 58, 73, 43, 52], ⟨47, true, (116481/1000000)⟩⟩]
def state51 : List Endpoint := [⟨47, true, (116481/1000000)⟩, ⟨346, true, (65693/500000)⟩, ⟨69, true, (98033/500000)⟩, ⟨268, true, (104757/1000000)⟩, ⟨126, true, (61989/500000)⟩, ⟨568, true, (54501/250000)⟩, ⟨78, true, (188603/1000000)⟩, ⟨46, true, (130949/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨47, true, (116481/1000000)⟩, ⟨346, true, (65693/500000)⟩, ⟨69, true, (98033/500000)⟩, ⟨268, true, (104757/1000000)⟩, ⟨126, true, (61989/500000)⟩, ⟨568, true, (54501/250000)⟩, ⟨78, true, (188603/1000000)⟩, ⟨46, true, (130949/1000000)⟩, ⟨479, true, (24289/250000)⟩, ⟨269, true, (14103/100000)⟩, ⟨18, true, (124581/1000000)⟩, ⟨14, true, (24903/200000)⟩, ⟨345, true, (27121/200000)⟩, ⟨489, true, (149899/1000000)⟩, ⟨148, true, (223363/1000000)⟩, ⟨248, true, (159831/1000000)⟩, ⟨48, true, (208637/1000000)⟩, ⟨358, true, (158687/1000000)⟩, ⟨234, true, (132641/1000000)⟩, ⟨689, true, (21117/62500)⟩, ⟨156, true, (33603/100000)⟩, ⟨145, true, (7763/25000)⟩, ⟨389, true, (78513/200000)⟩, ⟨139, true, (389509/1000000)⟩, ⟨137, true, (33603/100000)⟩, ⟨247, true, (168803/500000)⟩, ⟨245, true, (78651/200000)⟩, ⟨56, true, (66037/200000)⟩, ⟨25, true, (394827/1000000)⟩, ⟨678, true, (2373/15625)⟩, ⟨279, true, (68763/500000)⟩, ⟨17, true, (9923/100000)⟩, ⟨27, true, (208827/1000000)⟩, ⟨26, true, (25521/200000)⟩, ⟨457, true, (3113/25000)⟩, ⟨456, true, (41451/200000)⟩, ⟨368, true, (12443/100000)⟩, ⟨179, true, (62583/500000)⟩, ⟨467, true, (75803/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 29, 30, 31, 32, 35, 37, 38, 39, 41, 43, 44, 45, 47, 49, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [15, 62, 13, 79, 77, 34, 53], ⟨578, true, (131457/1000000)⟩⟩, ⟨.polynomial 75, [70, 25, 18, 68, 76, 67, 46], ⟨178, true, (178619/1000000)⟩⟩, ⟨.polynomial 24, [76, 89, 45, 38, 44, 7, 59], ⟨168, true, (115873/1000000)⟩⟩, ⟨.polynomial 76, [21, 63, 28, 25, 88, 16, 54], ⟨347, true, (53249/250000)⟩⟩, ⟨.polynomial 77, [37, 11, 86], ⟨24, true, (175777/500000)⟩⟩, ⟨.polynomial 86, [95, 12, 6], ⟨34, true, (71067/200000)⟩⟩, ⟨.polynomial 29, [92, 15, 77], ⟨239, true, (32703/100000)⟩⟩, ⟨.polynomial 78, [11, 10, 4], ⟨128, true, (10769/31250)⟩⟩]
def state52 : List Endpoint := [⟨128, true, (10769/31250)⟩, ⟨239, true, (32703/100000)⟩, ⟨34, true, (71067/200000)⟩, ⟨24, true, (175777/500000)⟩, ⟨347, true, (53249/250000)⟩, ⟨168, true, (115873/1000000)⟩, ⟨178, true, (178619/1000000)⟩, ⟨578, true, (131457/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 87, [86, 11, 37], ⟨278, true, (349629/1000000)⟩⟩, ⟨.polynomial 32, [5, 79, 17], ⟨349, true, (25197/62500)⟩⟩, ⟨.polynomial 88, [48, 18, 71], ⟨469, true, (170881/500000)⟩⟩, ⟨.polynomial 79, [9, 48, 71], ⟨189, true, (79357/200000)⟩⟩, ⟨.polynomial 37, [33], ⟨134, false, (17237/25000)⟩⟩, ⟨.polynomial 38, [25], ⟨135, false, (172879/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 93, 103, 46, 30, 29, 83], ⟨478, true, (117593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 18, 102, 48, 26, 98, 29], ⟨146, true, (97443/500000)⟩⟩]
def state53 : List Endpoint := [⟨146, true, (97443/500000)⟩, ⟨478, true, (117593/1000000)⟩, ⟨135, false, (172879/200000)⟩, ⟨134, false, (17237/25000)⟩, ⟨189, true, (79357/200000)⟩, ⟨469, true, (170881/500000)⟩, ⟨349, true, (25197/62500)⟩, ⟨278, true, (349629/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 19, 103, 49, 16, 41, 1], ⟨467, true, (30491/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 57, 44, 107, 105, 40, 82], ⟨169, true, (102349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 54, 105, 108, 49, 42, 16], ⟨167, true, (75159/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 18, 25, 108, 107, 84, 7], ⟨179, true, (7827/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 55, 100, 102, 112, 31, 63], ⟨16, true, (24821/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 10, 30, 103, 105, 96, 43], ⟨368, true, (24957/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 30, 52, 47, 106, 97, 44], ⟨378, true, (41677/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 42, 32, 26, 49, 92, 91], ⟨456, true, (104371/500000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (104371/500000)⟩, ⟨378, true, (41677/200000)⟩, ⟨368, true, (24957/200000)⟩, ⟨16, true, (24821/250000)⟩, ⟨179, true, (7827/62500)⟩, ⟨167, true, (75159/500000)⟩, ⟨169, true, (102349/500000)⟩, ⟨467, true, (30491/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [75, 84, 54, 15, 50, 93, 92], ⟨457, true, (62429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 98, 26, 118, 20, 117], ⟨26, true, (63937/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 46, 99, 66, 71, 74], ⟨456, false, (408857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 93, 51, 68, 120, 55, 119], ⟨27, true, (105167/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [78, 10, 99, 101, 103, 42, 41], ⟨468, true, (118239/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [78, 89, 99, 6, 71, 39, 117], ⟨17, true, (99293/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [79, 90, 100, 7, 23, 107], ⟨279, true, (137617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 11, 39, 98, 2, 28, 50], ⟨678, true, (152257/1000000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (152257/1000000)⟩, ⟨279, true, (137617/1000000)⟩, ⟨17, true, (99293/1000000)⟩, ⟨468, true, (118239/1000000)⟩, ⟨27, true, (105167/500000)⟩, ⟨456, false, (408857/1000000)⟩, ⟨26, true, (63937/500000)⟩, ⟨457, true, (62429/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨678, true, (152257/1000000)⟩, ⟨279, true, (137617/1000000)⟩, ⟨17, true, (99293/1000000)⟩, ⟨27, true, (105167/500000)⟩, ⟨456, false, (408857/1000000)⟩, ⟨26, true, (63937/500000)⟩, ⟨457, true, (62429/500000)⟩, ⟨456, true, (104371/500000)⟩, ⟨378, true, (41677/200000)⟩, ⟨368, true, (24957/200000)⟩, ⟨16, true, (24821/250000)⟩, ⟨179, true, (7827/62500)⟩, ⟨167, true, (75159/500000)⟩, ⟨169, true, (102349/500000)⟩, ⟨467, true, (30491/200000)⟩, ⟨135, false, (172879/200000)⟩, ⟨134, false, (17237/25000)⟩, ⟨349, true, (25197/62500)⟩, ⟨128, true, (10769/31250)⟩, ⟨239, true, (32703/100000)⟩, ⟨34, true, (71067/200000)⟩, ⟨347, true, (53249/250000)⟩, ⟨168, true, (115873/1000000)⟩, ⟨178, true, (178619/1000000)⟩, ⟨578, true, (131457/1000000)⟩, ⟨47, true, (116481/1000000)⟩, ⟨69, true, (98033/500000)⟩, ⟨479, true, (24289/250000)⟩, ⟨345, true, (27121/200000)⟩, ⟨248, true, (159831/1000000)⟩, ⟨56, true, (66037/200000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 24, 25, 26, 28, 29, 30, 31, 32, 34, 40, 44, 47, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 23, 24, 58, 30, 10, 79], ⟨67, true, (144459/1000000)⟩⟩, ⟨.polynomial 40, [4, 82, 72], ⟨25, true, (198167/500000)⟩⟩, ⟨.polynomial 42, [84, 1, 66], ⟨37, true, (330459/1000000)⟩⟩, ⟨.polynomial 44, [28, 84, 9], ⟨45, true, (334339/1000000)⟩⟩, ⟨.polynomial 45, [85, 3, 60], ⟨56, true, (330459/1000000)⟩⟩, ⟨.polynomial 48, [79, 77, 12], ⟨245, true, (197371/500000)⟩⟩, ⟨.polynomial 49, [80, 76, 20], ⟨247, true, (67691/200000)⟩⟩, ⟨.polynomial 53, [72, 71, 19], ⟨137, true, (168159/500000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (168159/500000)⟩, ⟨247, true, (67691/200000)⟩, ⟨245, true, (197371/500000)⟩, ⟨56, true, (330459/1000000)⟩, ⟨45, true, (334339/1000000)⟩, ⟨37, true, (330459/1000000)⟩, ⟨25, true, (198167/500000)⟩, ⟨67, true, (144459/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [73, 17, 30], ⟨138, true, (166829/500000)⟩⟩, ⟨.polynomial 55, [74, 72, 22], ⟨139, true, (195349/500000)⟩⟩, ⟨.polynomial 56, [18, 72, 62], ⟨389, true, (78877/200000)⟩⟩, ⟨.polynomial 57, [17, 70, 69], ⟨145, true, (155429/500000)⟩⟩, ⟨.polynomial 58, [71, 39, 23], ⟨149, true, (78847/250000)⟩⟩, ⟨.polynomial 90, [27, 40, 66], ⟨469, true, (342611/1000000)⟩⟩, ⟨.polynomial 81, [72, 70, 26], ⟨156, true, (168159/500000)⟩⟩, ⟨.polynomial 82, [38, 26, 67], ⟨189, true, (396851/1000000)⟩⟩]
def state57 : List Endpoint := [⟨189, true, (396851/1000000)⟩, ⟨156, true, (168159/500000)⟩, ⟨469, true, (342611/1000000)⟩, ⟨149, true, (78847/250000)⟩, ⟨145, true, (155429/500000)⟩, ⟨389, true, (78877/200000)⟩, ⟨139, true, (195349/500000)⟩, ⟨138, true, (166829/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [16, 69, 68], ⟨689, true, (338257/1000000)⟩⟩, ⟨.polynomial 60, [93, 90, 36, 46, 60], ⟨234, true, (133271/1000000)⟩⟩, ⟨.polynomial 61, [46, 9, 85, 84, 34], ⟨358, true, (2488/15625)⟩⟩, ⟨.polynomial 62, [39, 80, 15, 86, 56], ⟨48, true, (104803/500000)⟩⟩, ⟨.polynomial 63, [2, 81, 14, 87, 57], ⟨248, true, (80237/500000)⟩⟩, ⟨.polynomial 6, [89, 82, 88, 9, 58], ⟨148, true, (111733/500000)⟩⟩, ⟨.polynomial 64, [89, 82, 39, 83, 59], ⟨489, true, (150791/1000000)⟩⟩, ⟨.polynomial 66, [89, 84, 4, 11, 61], ⟨345, true, (13587/100000)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (13587/100000)⟩, ⟨489, true, (150791/1000000)⟩, ⟨148, true, (111733/500000)⟩, ⟨248, true, (80237/500000)⟩, ⟨48, true, (104803/500000)⟩, ⟨358, true, (2488/15625)⟩, ⟨234, true, (133271/1000000)⟩, ⟨689, true, (338257/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [5, 84, 55, 85, 61], ⟨589, true, (73293/500000)⟩⟩, ⟨.polynomial 8, [109, 12, 105, 100, 69], ⟨14, true, (62287/500000)⟩⟩, ⟨.polynomial 83, [110, 10, 106, 44, 70], ⟨18, true, (124853/1000000)⟩⟩, ⟨.polynomial 91, [101, 82, 99, 13, 31], ⟨269, true, (141393/1000000)⟩⟩, ⟨.polynomial 68, [101, 80, 29, 5, 71], ⟨479, true, (3041/31250)⟩⟩, ⟨.polynomial 84, [8, 55, 6, 34, 102, 108, 72], ⟨46, true, (32883/250000)⟩⟩, ⟨.polynomial 69, [91, 27, 11, 55, 97, 111, 67], ⟨78, true, (189311/1000000)⟩⟩, ⟨.polynomial 17, [14, 25, 6, 105, 86, 10, 76], ⟨568, true, (218973/1000000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (218973/1000000)⟩, ⟨78, true, (189311/1000000)⟩, ⟨46, true, (32883/250000)⟩, ⟨479, true, (3041/31250)⟩, ⟨269, true, (141393/1000000)⟩, ⟨18, true, (124853/1000000)⟩, ⟨14, true, (62287/500000)⟩, ⟨589, true, (73293/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 71, [93, 110, 13, 106, 99, 104, 69], ⟨268, true, (104923/1000000)⟩⟩, ⟨.polynomial 72, [28, 23, 88, 67, 69, 98, 48], ⟨69, true, (98379/500000)⟩⟩, ⟨.polynomial 73, [13, 97, 11, 112, 107, 43, 77], ⟨346, true, (13183/100000)⟩⟩, ⟨.polynomial 85, [118, 94, 70, 56, 69, 41, 50], ⟨47, true, (58461/500000)⟩⟩, ⟨.polynomial 74, [15, 90, 13, 107, 105, 42, 81], ⟨578, true, (8243/62500)⟩⟩, ⟨.polynomial 75, [98, 29, 18, 96, 104, 95, 74], ⟨178, true, (178873/1000000)⟩⟩, ⟨.polynomial 24, [104, 117, 73, 47, 72, 6, 87], ⟨168, true, (29009/250000)⟩⟩, ⟨.polynomial 76, [21, 91, 32, 28, 116, 16, 82], ⟨347, true, (214429/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (214429/1000000)⟩, ⟨168, true, (29009/250000)⟩, ⟨178, true, (178873/1000000)⟩, ⟨578, true, (8243/62500)⟩, ⟨47, true, (58461/500000)⟩, ⟨346, true, (13183/100000)⟩, ⟨69, true, (98379/500000)⟩, ⟨268, true, (104923/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨347, true, (214429/1000000)⟩, ⟨168, true, (29009/250000)⟩, ⟨178, true, (178873/1000000)⟩, ⟨578, true, (8243/62500)⟩, ⟨47, true, (58461/500000)⟩, ⟨346, true, (13183/100000)⟩, ⟨69, true, (98379/500000)⟩, ⟨268, true, (104923/1000000)⟩, ⟨78, true, (189311/1000000)⟩, ⟨46, true, (32883/250000)⟩, ⟨479, true, (3041/31250)⟩, ⟨269, true, (141393/1000000)⟩, ⟨18, true, (124853/1000000)⟩, ⟨14, true, (62287/500000)⟩, ⟨345, true, (13587/100000)⟩, ⟨489, true, (150791/1000000)⟩, ⟨148, true, (111733/500000)⟩, ⟨248, true, (80237/500000)⟩, ⟨48, true, (104803/500000)⟩, ⟨689, true, (338257/1000000)⟩, ⟨156, true, (168159/500000)⟩, ⟨145, true, (155429/500000)⟩, ⟨389, true, (78877/200000)⟩, ⟨139, true, (195349/500000)⟩, ⟨137, true, (168159/500000)⟩, ⟨247, true, (67691/200000)⟩, ⟨245, true, (197371/500000)⟩, ⟨56, true, (330459/1000000)⟩, ⟨25, true, (198167/500000)⟩, ⟨678, true, (152257/1000000)⟩, ⟨279, true, (137617/1000000)⟩, ⟨17, true, (99293/1000000)⟩, ⟨27, true, (105167/500000)⟩, ⟨26, true, (63937/500000)⟩, ⟨456, true, (104371/500000)⟩, ⟨368, true, (24957/200000)⟩, ⟨179, true, (7827/62500)⟩, ⟨467, true, (30491/200000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 32, 33, 34, 35, 38, 40, 41, 42, 43, 45, 47, 49, 51, 54, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [33, 9, 80], ⟨24, true, (176203/500000)⟩⟩, ⟨.polynomial 86, [89, 10, 6], ⟨34, true, (178181/500000)⟩⟩, ⟨.polynomial 29, [86, 13, 71], ⟨239, true, (327393/1000000)⟩⟩, ⟨.polynomial 87, [79, 10, 32], ⟨278, true, (17509/50000)⟩⟩, ⟨.polynomial 32, [4, 72, 14], ⟨349, true, (404741/1000000)⟩⟩, ⟨.polynomial 88, [42, 15, 64], ⟨469, true, (342767/1000000)⟩⟩, ⟨.polynomial 79, [8, 42, 64], ⟨189, true, (79421/200000)⟩⟩, ⟨.polynomial 37, [28], ⟨134, false, (344571/500000)⟩⟩]
def state61 : List Endpoint := [⟨134, false, (344571/500000)⟩, ⟨189, true, (79421/200000)⟩, ⟨469, true, (342767/1000000)⟩, ⟨349, true, (404741/1000000)⟩, ⟨278, true, (17509/50000)⟩, ⟨239, true, (327393/1000000)⟩, ⟨34, true, (178181/500000)⟩, ⟨24, true, (176203/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 38, [22], ⟨135, false, (86413/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 86, 96, 41, 27, 26, 76], ⟨478, true, (11781/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 17, 95, 43, 23, 91, 26], ⟨146, true, (194991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 18, 96, 44, 15, 36, 1], ⟨467, true, (152913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 51, 39, 100, 98, 35, 75], ⟨169, true, (205239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 48, 98, 101, 44, 37, 15], ⟨167, true, (9403/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 17, 22, 101, 100, 77, 7], ⟨179, true, (62633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 49, 93, 95, 105, 28, 57], ⟨16, true, (24823/250000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (24823/250000)⟩, ⟨179, true, (62633/500000)⟩, ⟨167, true, (9403/62500)⟩, ⟨169, true, (205239/1000000)⟩, ⟨467, true, (152913/1000000)⟩, ⟨146, true, (194991/1000000)⟩, ⟨478, true, (11781/100000)⟩, ⟨135, false, (86413/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 10, 27, 96, 98, 89, 38], ⟨368, true, (62489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 27, 47, 42, 99, 90, 39], ⟨378, true, (104689/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 37, 29, 25, 44, 85, 84], ⟨456, true, (26181/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 77, 49, 15, 45, 86, 85], ⟨457, true, (15627/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 91, 25, 111, 19, 110], ⟨26, true, (64003/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 41, 92, 60, 64, 67], ⟨456, false, (102179/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 86, 46, 62, 113, 50, 112], ⟨27, true, (211057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 10, 92, 94, 96, 39, 38], ⟨468, true, (118373/1000000)⟩⟩]
def state63 : List Endpoint := [⟨468, true, (118373/1000000)⟩, ⟨27, true, (211057/1000000)⟩, ⟨456, false, (102179/250000)⟩, ⟨26, true, (64003/500000)⟩, ⟨457, true, (15627/125000)⟩, ⟨456, true, (26181/125000)⟩, ⟨378, true, (104689/500000)⟩, ⟨368, true, (62489/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨468, true, (118373/1000000)⟩, ⟨27, true, (211057/1000000)⟩, ⟨456, false, (102179/250000)⟩, ⟨26, true, (64003/500000)⟩, ⟨457, true, (15627/125000)⟩, ⟨456, true, (26181/125000)⟩, ⟨378, true, (104689/500000)⟩, ⟨368, true, (62489/500000)⟩, ⟨16, true, (24823/250000)⟩, ⟨179, true, (62633/500000)⟩, ⟨167, true, (9403/62500)⟩, ⟨169, true, (205239/1000000)⟩, ⟨467, true, (152913/1000000)⟩, ⟨135, false, (86413/100000)⟩, ⟨134, false, (344571/500000)⟩, ⟨349, true, (404741/1000000)⟩, ⟨239, true, (327393/1000000)⟩, ⟨34, true, (178181/500000)⟩, ⟨347, true, (214429/1000000)⟩, ⟨168, true, (29009/250000)⟩, ⟨178, true, (178873/1000000)⟩, ⟨578, true, (8243/62500)⟩, ⟨47, true, (58461/500000)⟩, ⟨69, true, (98379/500000)⟩, ⟨479, true, (3041/31250)⟩, ⟨18, true, (124853/1000000)⟩, ⟨345, true, (13587/100000)⟩, ⟨248, true, (80237/500000)⟩, ⟨689, true, (338257/1000000)⟩, ⟨56, true, (330459/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 21, 22, 24, 25, 26, 27, 28, 30, 34, 36, 38, 41, 43, 51, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [39, 49, 59, 6, 33, 25, 77], ⟨17, true, (99329/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [40, 50, 60, 7, 17, 67], ⟨279, true, (68833/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 11, 26, 58, 2, 21, 30], ⟨678, true, (3049/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 23, 24, 58, 32, 11, 79], ⟨67, true, (72297/500000)⟩⟩, ⟨.polynomial 40, [5, 82, 72], ⟨25, true, (397057/1000000)⟩⟩, ⟨.polynomial 42, [84, 1, 66], ⟨37, true, (165297/500000)⟩⟩, ⟨.polynomial 44, [28, 84, 10], ⟨45, true, (167469/500000)⟩⟩, ⟨.polynomial 45, [85, 3, 60], ⟨56, true, (165297/500000)⟩⟩]
def state64 : List Endpoint := [⟨56, true, (165297/500000)⟩, ⟨45, true, (167469/500000)⟩, ⟨37, true, (165297/500000)⟩, ⟨25, true, (397057/1000000)⟩, ⟨67, true, (72297/500000)⟩, ⟨678, true, (3049/20000)⟩, ⟨279, true, (68833/500000)⟩, ⟨17, true, (99329/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 48, [79, 77, 13], ⟨245, true, (49431/125000)⟩⟩, ⟨.polynomial 49, [80, 76, 21], ⟨247, true, (338913/1000000)⟩⟩, ⟨.polynomial 53, [72, 71, 20], ⟨137, true, (5257/15625)⟩⟩, ⟨.polynomial 54, [73, 18, 30], ⟨138, true, (167007/500000)⟩⟩, ⟨.polynomial 55, [74, 72, 23], ⟨139, true, (391239/1000000)⟩⟩, ⟨.polynomial 56, [19, 72, 62], ⟨389, true, (197689/500000)⟩⟩, ⟨.polynomial 57, [18, 70, 69], ⟨145, true, (38877/125000)⟩⟩, ⟨.polynomial 58, [71, 39, 24], ⟨149, true, (157789/500000)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (157789/500000)⟩, ⟨145, true, (38877/125000)⟩, ⟨389, true, (197689/500000)⟩, ⟨139, true, (391239/1000000)⟩, ⟨138, true, (167007/500000)⟩, ⟨137, true, (5257/15625)⟩, ⟨247, true, (338913/1000000)⟩, ⟨245, true, (49431/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 90, [28, 40, 66], ⟨469, true, (13729/40000)⟩⟩, ⟨.polynomial 81, [72, 70, 27], ⟨156, true, (5257/15625)⟩⟩, ⟨.polynomial 59, [15, 68, 67], ⟨689, true, (6769/20000)⟩⟩, ⟨.polynomial 60, [92, 89, 35, 46, 60], ⟨234, true, (133577/1000000)⟩⟩, ⟨.polynomial 61, [46, 8, 84, 83, 34], ⟨358, true, (159509/1000000)⟩⟩, ⟨.polynomial 62, [38, 79, 14, 85, 56], ⟨48, true, (2101/10000)⟩⟩, ⟨.polynomial 63, [2, 80, 13, 86, 57], ⟨248, true, (80391/500000)⟩⟩, ⟨.polynomial 6, [88, 81, 87, 8, 58], ⟨148, true, (111757/500000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (111757/500000)⟩, ⟨248, true, (80391/500000)⟩, ⟨48, true, (2101/10000)⟩, ⟨358, true, (159509/1000000)⟩, ⟨234, true, (133577/1000000)⟩, ⟨689, true, (6769/20000)⟩, ⟨156, true, (5257/15625)⟩, ⟨469, true, (13729/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [88, 81, 39, 82, 59], ⟨489, true, (75637/500000)⟩⟩, ⟨.polynomial 66, [88, 83, 4, 10, 61], ⟨345, true, (136003/1000000)⟩⟩, ⟨.polynomial 67, [5, 83, 56, 84, 61], ⟨589, true, (14667/100000)⟩⟩, ⟨.polynomial 8, [108, 11, 104, 99, 69], ⟨14, true, (62303/500000)⟩⟩, ⟨.polynomial 91, [99, 80, 97, 11, 30], ⟨269, true, (70791/500000)⟩⟩, ⟨.polynomial 68, [99, 78, 27, 4, 70], ⟨479, true, (24349/250000)⟩⟩, ⟨.polynomial 84, [7, 53, 5, 33, 100, 106, 71], ⟨46, true, (131821/1000000)⟩⟩, ⟨.polynomial 69, [89, 25, 10, 53, 95, 109, 66], ⟨78, true, (189687/1000000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (189687/1000000)⟩, ⟨46, true, (131821/1000000)⟩, ⟨479, true, (24349/250000)⟩, ⟨269, true, (70791/500000)⟩, ⟨14, true, (62303/500000)⟩, ⟨589, true, (14667/100000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨489, true, (75637/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨78, true, (189687/1000000)⟩, ⟨46, true, (131821/1000000)⟩, ⟨479, true, (24349/250000)⟩, ⟨269, true, (70791/500000)⟩, ⟨14, true, (62303/500000)⟩, ⟨589, true, (14667/100000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨489, true, (75637/500000)⟩, ⟨148, true, (111757/500000)⟩, ⟨248, true, (80391/500000)⟩, ⟨48, true, (2101/10000)⟩, ⟨358, true, (159509/1000000)⟩, ⟨234, true, (133577/1000000)⟩, ⟨689, true, (6769/20000)⟩, ⟨156, true, (5257/15625)⟩, ⟨145, true, (38877/125000)⟩, ⟨389, true, (197689/500000)⟩, ⟨139, true, (391239/1000000)⟩, ⟨137, true, (5257/15625)⟩, ⟨247, true, (338913/1000000)⟩, ⟨245, true, (49431/125000)⟩, ⟨56, true, (165297/500000)⟩, ⟨25, true, (397057/1000000)⟩, ⟨678, true, (3049/20000)⟩, ⟨279, true, (68833/500000)⟩, ⟨17, true, (99329/1000000)⟩, ⟨27, true, (211057/1000000)⟩, ⟨26, true, (64003/500000)⟩, ⟨457, true, (15627/125000)⟩, ⟨368, true, (62489/500000)⟩, ⟨179, true, (62633/500000)⟩, ⟨467, true, (152913/1000000)⟩, ⟨135, false, (86413/100000)⟩, ⟨347, true, (214429/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 23, 24, 27, 29, 30, 31, 33, 35, 36, 39, 41, 44, 45, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 17, [13, 20, 5, 71, 54, 9, 45], ⟨568, true, (2743/12500)⟩⟩, ⟨.polynomial 71, [61, 76, 12, 72, 66, 70, 39], ⟨268, true, (105007/1000000)⟩⟩, ⟨.polynomial 73, [11, 64, 9, 77, 72, 31, 46], ⟨346, true, (132067/1000000)⟩⟩, ⟨.polynomial 85, [83, 61, 40, 36, 39, 31, 35], ⟨47, true, (117157/1000000)⟩⟩, ⟨.polynomial 74, [13, 57, 11, 72, 70, 32, 49], ⟨578, true, (132097/1000000)⟩⟩, ⟨.polynomial 75, [65, 23, 16, 63, 70, 62, 43], ⟨178, true, (44749/250000)⟩⟩, ⟨.polynomial 24, [70, 82, 43, 35, 42, 5, 54], ⟨168, true, (58059/500000)⟩⟩, ⟨.polynomial 76, [19, 58, 26, 23, 81, 14, 51], ⟨347, true, (107603/500000)⟩⟩]
def state68 : List Endpoint := [⟨347, true, (107603/500000)⟩, ⟨168, true, (58059/500000)⟩, ⟨178, true, (44749/250000)⟩, ⟨578, true, (132097/1000000)⟩, ⟨47, true, (117157/1000000)⟩, ⟨346, true, (132067/1000000)⟩, ⟨268, true, (105007/1000000)⟩, ⟨568, true, (2743/12500)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 77, [35, 9, 79], ⟨24, true, (352827/1000000)⟩⟩, ⟨.polynomial 86, [88, 10, 6], ⟨34, true, (44611/125000)⟩⟩, ⟨.polynomial 29, [85, 13, 72], ⟨239, true, (163791/500000)⟩⟩, ⟨.polynomial 87, [78, 9, 34], ⟨278, true, (350457/1000000)⟩⟩, ⟨.polynomial 32, [4, 73, 14], ⟨349, true, (202801/500000)⟩⟩, ⟨.polynomial 88, [44, 15, 65], ⟨469, true, (343309/1000000)⟩⟩, ⟨.polynomial 79, [8, 44, 65], ⟨189, true, (198631/500000)⟩⟩, ⟨.polynomial 37, [30], ⟨134, false, (86123/125000)⟩⟩]
def state69 : List Endpoint := [⟨134, false, (86123/125000)⟩, ⟨189, true, (198631/500000)⟩, ⟨469, true, (343309/1000000)⟩, ⟨349, true, (202801/500000)⟩, ⟨278, true, (350457/1000000)⟩, ⟨239, true, (163791/500000)⟩, ⟨34, true, (44611/125000)⟩, ⟨24, true, (352827/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 38, [22], ⟨135, false, (863997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 85, 95, 43, 27, 26, 77], ⟨478, true, (58959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 16, 94, 45, 22, 90, 26], ⟨146, true, (48761/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 17, 95, 46, 15, 38, 1], ⟨467, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 54, 41, 99, 97, 37, 76], ⟨169, true, (205489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 50, 97, 100, 46, 39, 15], ⟨167, true, (150513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 17, 22, 100, 99, 78, 7], ⟨179, true, (125283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 9, 26, 94, 96, 88, 39], ⟨368, true, (125083/1000000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (125083/1000000)⟩, ⟨179, true, (125283/1000000)⟩, ⟨167, true, (150513/1000000)⟩, ⟨169, true, (205489/1000000)⟩, ⟨467, true, (38289/250000)⟩, ⟨146, true, (48761/250000)⟩, ⟨478, true, (58959/500000)⟩, ⟨135, false, (863997/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 26, 48, 43, 97, 89, 40], ⟨378, true, (656/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 38, 28, 23, 45, 85, 84], ⟨456, true, (209787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 77, 50, 14, 46, 86, 85], ⟨457, true, (125091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 90, 24, 109, 18, 108], ⟨26, true, (128071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 42, 91, 62, 66, 69], ⟨456, false, (8173/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 86, 47, 64, 111, 51, 110], ⟨27, true, (105701/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 9, 92, 93, 95, 38, 37], ⟨468, true, (23689/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [73, 82, 92, 6, 20, 97], ⟨279, true, (137691/1000000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (137691/1000000)⟩, ⟨468, true, (23689/200000)⟩, ⟨27, true, (105701/500000)⟩, ⟨456, false, (8173/20000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨457, true, (125091/1000000)⟩, ⟨456, true, (209787/1000000)⟩, ⟨378, true, (656/3125)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨279, true, (137691/1000000)⟩, ⟨468, true, (23689/200000)⟩, ⟨27, true, (105701/500000)⟩, ⟨456, false, (8173/20000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨457, true, (125091/1000000)⟩, ⟨456, true, (209787/1000000)⟩, ⟨378, true, (656/3125)⟩, ⟨368, true, (125083/1000000)⟩, ⟨179, true, (125283/1000000)⟩, ⟨167, true, (150513/1000000)⟩, ⟨467, true, (38289/250000)⟩, ⟨135, false, (863997/1000000)⟩, ⟨134, false, (86123/125000)⟩, ⟨349, true, (202801/500000)⟩, ⟨239, true, (163791/500000)⟩, ⟨34, true, (44611/125000)⟩, ⟨347, true, (107603/500000)⟩, ⟨168, true, (58059/500000)⟩, ⟨47, true, (117157/1000000)⟩, ⟨479, true, (24349/250000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨248, true, (80391/500000)⟩, ⟨689, true, (6769/20000)⟩, ⟨356, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 19, 21, 22, 24, 25, 28, 34, 38, 41, 45, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [29, 9, 20, 43, 1, 18, 23], ⟨678, true, (152547/1000000)⟩⟩, ⟨.polynomial 44, [20, 63, 6], ⟨45, true, (20953/62500)⟩⟩, ⟨.polynomial 48, [58, 56, 8], ⟨245, true, (395787/1000000)⟩⟩, ⟨.polynomial 49, [59, 55, 14], ⟨247, true, (84789/250000)⟩⟩, ⟨.polynomial 54, [52, 12, 22], ⟨138, true, (334201/1000000)⟩⟩, ⟨.polynomial 56, [12, 51, 41], ⟨389, true, (4949/12500)⟩⟩, ⟨.polynomial 57, [11, 49, 48], ⟨145, true, (311091/1000000)⟩⟩, ⟨.polynomial 90, [18, 27, 44], ⟨469, true, (5368/15625)⟩⟩]
def state72 : List Endpoint := [⟨469, true, (5368/15625)⟩, ⟨145, true, (311091/1000000)⟩, ⟨389, true, (4949/12500)⟩, ⟨138, true, (334201/1000000)⟩, ⟨247, true, (84789/250000)⟩, ⟨245, true, (395787/1000000)⟩, ⟨45, true, (20953/62500)⟩, ⟨678, true, (152547/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 81, [50, 48, 18], ⟨156, true, (336513/1000000)⟩⟩, ⟨.polynomial 60, [66, 64, 24, 31, 41], ⟨234, true, (133727/1000000)⟩⟩, ⟨.polynomial 61, [31, 5, 60, 59, 23], ⟨358, true, (159647/1000000)⟩⟩, ⟨.polynomial 62, [27, 56, 9, 61, 38], ⟨48, true, (42071/200000)⟩⟩, ⟨.polynomial 63, [2, 57, 9, 62, 39], ⟨248, true, (16093/100000)⟩⟩, ⟨.polynomial 64, [63, 57, 27, 58, 40], ⟨489, true, (30307/200000)⟩⟩, ⟨.polynomial 66, [63, 59, 3, 7, 42], ⟨345, true, (136069/1000000)⟩⟩, ⟨.polynomial 91, [71, 54, 69, 7, 18], ⟨269, true, (141679/1000000)⟩⟩]
def state73 : List Endpoint := [⟨269, true, (141679/1000000)⟩, ⟨345, true, (136069/1000000)⟩, ⟨489, true, (30307/200000)⟩, ⟨248, true, (16093/100000)⟩, ⟨48, true, (42071/200000)⟩, ⟨358, true, (159647/1000000)⟩, ⟨234, true, (133727/1000000)⟩, ⟨156, true, (336513/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 68, [71, 52, 16, 2, 48], ⟨479, true, (97441/1000000)⟩⟩, ⟨.polynomial 71, [62, 76, 6, 73, 67, 71, 44], ⟨268, true, (105049/1000000)⟩⟩, ⟨.polynomial 85, [82, 61, 44, 35, 43, 23, 30], ⟨47, true, (58641/500000)⟩⟩, ⟨.polynomial 76, [9, 55, 15, 13, 77, 5, 51], ⟨347, true, (26953/125000)⟩⟩, ⟨.polynomial 29, [79, 4, 67], ⟨239, true, (327679/1000000)⟩⟩, ⟨.polynomial 87, [73, 3, 20], ⟨278, true, (87649/250000)⟩⟩, ⟨.polynomial 32, [2, 68, 5], ⟨349, true, (81213/200000)⟩⟩, ⟨.polynomial 88, [34, 6, 60], ⟨469, true, (343597/1000000)⟩⟩]
def state74 : List Endpoint := [⟨469, true, (343597/1000000)⟩, ⟨349, true, (81213/200000)⟩, ⟨278, true, (87649/250000)⟩, ⟨239, true, (327679/1000000)⟩, ⟨347, true, (26953/125000)⟩, ⟨47, true, (58641/500000)⟩, ⟨268, true, (105049/1000000)⟩, ⟨479, true, (97441/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨469, true, (343597/1000000)⟩, ⟨349, true, (81213/200000)⟩, ⟨278, true, (87649/250000)⟩, ⟨239, true, (327679/1000000)⟩, ⟨47, true, (58641/500000)⟩, ⟨268, true, (105049/1000000)⟩, ⟨479, true, (97441/1000000)⟩, ⟨269, true, (141679/1000000)⟩, ⟨345, true, (136069/1000000)⟩, ⟨248, true, (16093/100000)⟩, ⟨48, true, (42071/200000)⟩, ⟨156, true, (336513/1000000)⟩, ⟨389, true, (4949/12500)⟩, ⟨247, true, (84789/250000)⟩, ⟨245, true, (395787/1000000)⟩, ⟨279, true, (137691/1000000)⟩, ⟨27, true, (105701/500000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 15, 18, 20, 21, 24, 26, 28, 48, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 38, [8], ⟨135, false, (863931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [26, 42, 50, 17, 11, 10, 35], ⟨478, true, (117973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [26, 7, 49, 19, 6, 15, 0], ⟨467, true, (30657/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [26, 3, 10, 47, 48, 41, 15], ⟨368, true, (125141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [27, 10, 19, 17, 49, 42, 16], ⟨378, true, (210213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [27, 31, 20, 7, 19, 39, 38], ⟨457, true, (125127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [5, 17, 43, 24, 25, 26], ⟨456, false, (408617/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [28, 33, 42, 2, 10, 46], ⟨279, true, (17213/125000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (17213/125000)⟩, ⟨456, false, (408617/1000000)⟩, ⟨457, true, (125127/1000000)⟩, ⟨378, true, (210213/1000000)⟩, ⟨368, true, (125141/1000000)⟩, ⟨467, true, (30657/200000)⟩, ⟨478, true, (117973/1000000)⟩, ⟨135, false, (863931/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 43, [58, 55, 4], ⟨38, true, (311141/1000000)⟩⟩, ⟨.polynomial 49, [53, 49, 6], ⟨247, true, (67857/200000)⟩⟩, ⟨.polynomial 50, [51, 2, 38], ⟨259, true, (40463/125000)⟩⟩, ⟨.polynomial 57, [5, 43, 42], ⟨145, true, (311127/1000000)⟩⟩, ⟨.polynomial 90, [9, 18, 39], ⟨469, true, (171863/500000)⟩⟩, ⟨.polynomial 64, [51, 46, 14, 47, 32], ⟨489, true, (37919/250000)⟩⟩, ⟨.polynomial 91, [58, 43, 56, 1, 7], ⟨269, true, (14173/100000)⟩⟩, ⟨.polynomial 68, [58, 41, 7, 1, 37], ⟨479, true, (48733/500000)⟩⟩]
def state76 : List Endpoint := [⟨479, true, (48733/500000)⟩, ⟨269, true, (14173/100000)⟩, ⟨489, true, (37919/250000)⟩, ⟨469, true, (171863/500000)⟩, ⟨145, true, (311127/1000000)⟩, ⟨259, true, (40463/125000)⟩, ⟨247, true, (67857/200000)⟩, ⟨38, true, (311141/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨479, true, (48733/500000)⟩, ⟨269, true, (14173/100000)⟩, ⟨145, true, (311127/1000000)⟩, ⟨259, true, (40463/125000)⟩, ⟨247, true, (67857/200000)⟩, ⟨38, true, (311141/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨159, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 4, 5, 6, 7, 34, 46, 52, 54, 55, 56, 57, 62, 63, 64, 67, 68] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 29, [13, 1, 8], ⟨239, true, (32773/100000)⟩⟩, ⟨.polynomial 37, [3], ⟨134, false, (688873/1000000)⟩⟩]
def state77 : List Endpoint := [⟨134, false, (688873/1000000)⟩, ⟨239, true, (32773/100000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-48733/500000),[])]
def factor2 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-67857/200000),[])]
def factor3 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]),(-1,[4])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-311141/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688873/1000000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-27417/200000),[])]
def factor10 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor17 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-32773/100000),[])]
def factor23 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor24 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-40463/125000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (48733/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((48733/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (67857/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((67857/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨38, true, (311141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((311141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨134, false, (688873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688873/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (27417/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((27417/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.simple_cap_costs.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (32773/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((32773/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (40463/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((40463/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((24799/200000),(287109/500000)), ((30917/250000),(109221/200000)), ((596007/1000000),(174737/200000)), ((26531/62500),(868541/1000000)), ((596007/1000000),(174737/200000)), ((26531/62500),(175201/200000)), ((286269/1000000),(736673/1000000)), ((24799/200000),(241121/500000)), ((198269/400000),(146533/200000)), ((567351/1000000),(853017/1000000)), ((163531/200000),1), ((5293/40000),(31657/55000)), ((30917/250000),(550131/1000000)), ((31677/40000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(17149/31250)), ((37213/62500),(109397/125000)), ((23343/55000),(220/251)), ((37213/62500),(220/251)), ((23343/55000),(220/251)), ((70513/250000),(73941/100000)), ((31/251),(241291/500000)), ((198269/400000),(368081/500000)), ((70913/125000),(213893/250000)), ((163501/200000),1), ((16431/125000),(31657/55000)), ((31/251),(552791/1000000)), ((79179/100000),1)]
def cutGroup0 : List Cut := [⟨0,6,true,(70513/250000)⟩, ⟨1,9,false,(213893/250000)⟩, ⟨2,9,true,(70913/125000)⟩, ⟨3,4,true,(37213/62500)⟩, ⟨3,8,false,(368081/500000)⟩, ⟨4,2,true,(37213/62500)⟩, ⟨5,11,true,(16431/125000)⟩, ⟨6,2,false,(109397/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30931/250000),(31657/55000)), ((31/251),(17149/31250)), ((37213/62500),(174767/200000)), ((23343/55000),(27143/31250)), ((37213/62500),(174767/200000)), ((23343/55000),(220/251)), ((35753/125000),(92341/125000)), ((30931/250000),(241291/500000)), ((198269/400000),(368081/500000)), ((70913/125000),(213893/250000)), ((163501/200000),1), ((16431/125000),(31657/55000)), ((31/251),(552791/1000000)), ((79179/100000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(27143/31250)⟩, ⟨8,7,true,(30931/250000)⟩, ⟨0,6,true,(35753/125000)⟩, ⟨9,6,false,(92341/125000)⟩, ⟨4,4,false,(109397/125000)⟩, ⟨10,0,true,(30931/250000)⟩, ⟨11,2,false,(174767/200000)⟩, ⟨12,4,false,(174767/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123963/1000000),(574291/1000000)), ((24731/200000),(17149/31250)), ((37213/62500),(174767/200000)), ((42447/100000),(27143/31250)), ((37213/62500),(174767/200000)), ((42447/100000),(175211/200000)), ((35753/125000),(92341/125000)), ((30931/250000),(241291/500000)), ((198269/400000),(368081/500000)), ((70913/125000),(213893/250000)), ((163501/200000),1), ((16431/125000),(31657/55000)), ((24723/200000),(552791/1000000)), ((79179/100000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(175211/200000)⟩, ⟨14,12,true,(24723/200000)⟩, ⟨15,1,true,(24723/200000)⟩, ⟨16,3,true,(42447/100000)⟩, ⟨17,0,false,(574291/1000000)⟩, ⟨18,5,true,(42447/100000)⟩, ⟨19,0,true,(123963/1000000)⟩, ⟨20,1,true,(24731/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123963/1000000),(574291/1000000)), ((24731/200000),(109221/200000)), ((37213/62500),(174737/200000)), ((42447/100000),(868541/1000000)), ((37213/62500),(174767/200000)), ((42447/100000),(175211/200000)), ((35753/125000),(92341/125000)), ((30931/250000),(241291/500000)), ((198269/400000),(368081/500000)), ((70913/125000),(213893/250000)), ((163531/200000),1), ((5293/40000),(31657/55000)), ((24731/200000),(550131/1000000)), ((31677/40000),1)]
def cutGroup3 : List Cut := [⟨5,11,true,(5293/40000)⟩, ⟨21,12,true,(24731/200000)⟩, ⟨22,1,false,(109221/200000)⟩, ⟨23,10,true,(163531/200000)⟩, ⟨23,13,true,(31677/40000)⟩, ⟨24,12,false,(550131/1000000)⟩, ⟨6,2,false,(174737/200000)⟩, ⟨7,3,false,(868541/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123963/1000000),(574291/1000000)), ((24731/200000),(109221/200000)), ((37213/62500),(174737/200000)), ((42447/100000),(868541/1000000)), ((596007/1000000),(174767/200000)), ((42447/100000),(87603/100000)), ((286269/1000000),(736673/1000000)), ((24799/200000),(241121/500000)), ((198269/400000),(368081/500000)), ((567351/1000000),(853017/1000000)), ((163531/200000),1), ((5293/40000),(31657/55000)), ((24731/200000),(550131/1000000)), ((31677/40000),1)]
def cutGroup4 : List Cut := [⟨25,5,false,(87603/100000)⟩, ⟨8,7,true,(24799/200000)⟩, ⟨0,6,true,(286269/1000000)⟩, ⟨9,6,false,(736673/1000000)⟩, ⟨26,7,false,(241121/500000)⟩, ⟨1,9,false,(853017/1000000)⟩, ⟨2,9,true,(567351/1000000)⟩, ⟨3,4,true,(596007/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24799/200000),(574291/1000000)), ((30917/250000),(109221/200000)), ((596007/1000000),(174737/200000)), ((26531/62500),(868541/1000000)), ((596007/1000000),(174737/200000)), ((42447/100000),(175201/200000)), ((286269/1000000),(736673/1000000)), ((24799/200000),(241121/500000)), ((198269/400000),(146533/200000)), ((567351/1000000),(853017/1000000)), ((163531/200000),1), ((5293/40000),(31657/55000)), ((30917/250000),(550131/1000000)), ((31677/40000),1)]
def cutGroup5 : List Cut := [⟨3,8,false,(146533/200000)⟩, ⟨4,2,true,(596007/1000000)⟩, ⟨4,4,false,(174737/200000)⟩, ⟨10,0,true,(24799/200000)⟩, ⟨13,5,false,(175201/200000)⟩, ⟨14,12,true,(30917/250000)⟩, ⟨15,1,true,(30917/250000)⟩, ⟨16,3,true,(26531/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨17,0,false,(287109/500000)⟩, ⟨18,5,true,(26531/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27862447671/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5875127187/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8652844033/1100000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((69983068957/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((6350205369/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2280775857/10000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-475272797007/11000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-46149308611/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3646173183/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((42998121083/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42239123991/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨357, false, (30241/80000)⟩, ⟨135, false, (174737/200000)⟩, ⟨345, false, (403993/1000000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨125, false, (8330667179/10000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨247, false, (147402917853/250000000000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨235, false, (750017/1000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (22102551313/200000000000)⟩, ⟨134, true, (26531/62500)⟩, ⟨345, true, (25263/200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (2280775857/10000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (70779552587/220000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (166153884027/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((166153884027/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (35969/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((35969/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (35969/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35969/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (37172450723/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((37172450723/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (4425999718991/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((4425999718991/11000000000000))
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
    cap_seed hs (3,5,8) false (403993/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((403993/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (30241/80000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((30241/80000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174737/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174737/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (403993/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((403993/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (219083/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((219083/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54963179613/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54963179613/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (8330667179/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8330667179/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (219083/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((219083/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (147402917853/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((147402917853/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (42239123991/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42239123991/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87104026169/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87104026169/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (632950502237/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((632950502237/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174737/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174737/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (632459066721/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((632459066721/1100000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (22102551313/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-22102551313/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (26531/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26531/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25263/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25263/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (2280775857/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2280775857/10000000000))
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
    floor_seed hs (2,4,1) true (26531/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26531/62500))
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
    floor_seed hs (0,5,8) false (70779552587/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-70779552587/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    signed_clause hs C83.terms (by simpa [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 60, 34], ⟨125, true, (414077/1000000)⟩⟩, ⟨.polynomial 1, [54, 44, 36], ⟨349, true, (4633/15625)⟩⟩, ⟨.polynomial 2, [90, 83, 89, 87, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [57, 47, 1, 52, 9], ⟨346, true, (97179/1000000)⟩⟩, ⟨.polynomial 4, [55, 48, 54, 53, 10], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [70, 43, 69, 44, 22], ⟨489, true, (54149/500000)⟩⟩, ⟨.polynomial 6, [60, 45, 58, 47, 17], ⟨148, true, (80973/500000)⟩⟩, ⟨.polynomial 7, [92, 69, 86, 81, 31], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (80973/500000)⟩, ⟨489, true, (54149/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (97179/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (4633/15625)⟩, ⟨125, true, (414077/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 44, 84, 76, 21], ⟨14, true, (59517/500000)⟩⟩, ⟨.polynomial 9, [6, 42, 85, 60, 15], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [93, 72, 89, 82, 19], ⟨27, true, (137281/1000000)⟩⟩, ⟨.polynomial 11, [93, 50, 89, 63, 19], ⟨48, true, (8643/62500)⟩⟩, ⟨.polynomial 12, [83, 6, 68, 64, 16], ⟨248, true, (110397/1000000)⟩⟩, ⟨.polynomial 13, [83, 39, 69, 56, 17], ⟨279, true, (66943/500000)⟩⟩, ⟨.polynomial 14, [75, 8, 70, 52, 29], ⟨589, true, (108129/1000000)⟩⟩, ⟨.polynomial 15, [70, 90, 54, 99, 67, 95, 23], ⟨46, true, (114713/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (114713/1000000)⟩, ⟨589, true, (108129/1000000)⟩, ⟨279, true, (66943/500000)⟩, ⟨248, true, (110397/1000000)⟩, ⟨48, true, (8643/62500)⟩, ⟨27, true, (137281/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59517/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 91, 79, 4, 83, 94, 39], ⟨456, true, (23907/200000)⟩⟩, ⟨.polynomial 17, [44, 86, 2, 84, 48, 4, 32], ⟨568, true, (16931/125000)⟩⟩, ⟨.polynomial 18, [67, 80, 64, 17, 66, 81, 36], ⟨167, true, (97471/1000000)⟩⟩, ⟨.polynomial 19, [68, 80, 63, 18, 66, 82, 37], ⟨169, true, (60267/500000)⟩⟩, ⟨.polynomial 20, [11, 12, 57, 105, 97, 75, 30], ⟨47, true, (52593/500000)⟩⟩, ⟨.polynomial 21, [47, 75, 63, 58, 64, 14, 23], ⟨378, true, (139853/1000000)⟩⟩, ⟨.polynomial 22, [9, 51, 16, 82, 78, 59, 37], ⟨178, true, (7097/62500)⟩⟩, ⟨.polynomial 23, [74, 98, 13, 68, 20, 5, 45], ⟨168, true, (25449/250000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (25449/250000)⟩, ⟨178, true, (7097/62500)⟩, ⟨378, true, (139853/1000000)⟩, ⟨47, true, (52593/500000)⟩, ⟨169, true, (60267/500000)⟩, ⟨167, true, (97471/1000000)⟩, ⟨568, true, (16931/125000)⟩, ⟨456, true, (23907/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [110, 8, 91], ⟨24, true, (300713/1000000)⟩⟩, ⟨.polynomial 25, [14, 104, 87], ⟨25, true, (323281/1000000)⟩⟩, ⟨.polynomial 26, [5, 105, 66], ⟨45, true, (145593/500000)⟩⟩, ⟨.polynomial 27, [100, 90, 22], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 28, [95, 91, 11], ⟨245, true, (61107/200000)⟩⟩, ⟨.polynomial 29, [91, 15, 59], ⟨259, true, (159943/500000)⟩⟩, ⟨.polynomial 30, [22, 73, 60], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 31, [80, 77, 12], ⟨137, true, (283471/1000000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (283471/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (159943/500000)⟩, ⟨245, true, (61107/200000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (145593/500000)⟩, ⟨25, true, (323281/1000000)⟩, ⟨24, true, (300713/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [81, 76, 12], ⟨139, true, (153267/500000)⟩⟩, ⟨.polynomial 33, [11, 76, 59], ⟨389, true, (325853/1000000)⟩⟩, ⟨.polynomial 34, [106, 50], ⟨234, true, (29549/250000)⟩⟩, ⟨.polynomial 35, [0], ⟨123, true, (29549/250000)⟩⟩, ⟨.polynomial 36, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 37, [88], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 105, 22, 124, 120, 109, 90], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 101, 118, 28, 124, 11], ⟨357, true, (34071/250000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (29549/250000)⟩, ⟨234, true, (29549/250000)⟩, ⟨389, true, (325853/1000000)⟩, ⟨139, true, (153267/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (29549/250000)⟩, ⟨234, true, (29549/250000)⟩, ⟨389, true, (325853/1000000)⟩, ⟨139, true, (153267/500000)⟩, ⟨137, true, (283471/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (159943/500000)⟩, ⟨245, true, (61107/200000)⟩, ⟨45, true, (145593/500000)⟩, ⟨25, true, (323281/1000000)⟩, ⟨24, true, (300713/1000000)⟩, ⟨168, true, (25449/250000)⟩, ⟨178, true, (7097/62500)⟩, ⟨47, true, (52593/500000)⟩, ⟨46, true, (114713/1000000)⟩, ⟨279, true, (66943/500000)⟩, ⟨248, true, (110397/1000000)⟩, ⟨48, true, (8643/62500)⟩, ⟨27, true, (137281/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59517/500000)⟩, ⟨148, true, (80973/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (97179/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨135, false, (174737/200000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨125, false, (8330667179/10000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨345, true, (25263/200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (2280775857/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 24, 26, 27, 28, 29, 30, 31, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 111, 112, 113, 115, 116, 117, 119, 120, 124, 125, 126, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [48, 78, 90, 22, 21, 20, 62], ⟨478, true, (12681/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 76, 88, 95, 13, 12, 63], ⟨456, true, (159433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [49, 77, 89, 96, 26, 85, 27], ⟨146, true, (175383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 78, 90, 97, 20, 84, 2], ⟨467, true, (130771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 30, 95, 96, 92, 11, 60], ⟨169, true, (161189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 6, 92, 97, 94, 13, 21], ⟨167, true, (63553/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [50, 69, 96, 23, 94, 65, 62], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [49, 5, 86, 89, 55, 51], ⟨56, false, (11901/20000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (11901/20000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (63553/500000)⟩, ⟨169, true, (161189/1000000)⟩, ⟨467, true, (130771/1000000)⟩, ⟨146, true, (175383/1000000)⟩, ⟨456, true, (159433/1000000)⟩, ⟨478, true, (12681/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 6, 87, 90, 103, 32, 31], ⟨16, true, (98623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 7, 88, 91, 89, 19], ⟨269, true, (436/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [52, 8, 89, 92, 51, 71], ⟨469, false, (38897/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 69, 30, 92, 95, 81, 17], ⟨378, true, (167133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 69, 89, 90, 17, 84, 83], ⟨347, true, (38653/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [51, 64, 3, 88, 24, 75, 74], ⟨456, true, (32133/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [52, 64, 33, 88, 18, 49, 48], ⟨137, false, (604231/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 65, 34, 89, 26, 77, 76], ⟨457, true, (23111/200000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (23111/200000)⟩, ⟨137, false, (604231/1000000)⟩, ⟨456, true, (32133/200000)⟩, ⟨347, true, (38653/250000)⟩, ⟨378, true, (167133/1000000)⟩, ⟨469, false, (38897/62500)⟩, ⟨269, true, (436/3125)⟩, ⟨16, true, (98623/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 13, 84, 43, 112, 30, 111], ⟨26, true, (7487/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 74, 25, 17, 113, 30, 112], ⟨27, true, (33543/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 75, 26, 18, 88, 80, 43], ⟨478, true, (51877/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 13, 86, 87, 89, 44, 0], ⟨468, true, (52633/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 15, 86, 88, 89, 29], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,1, false⟩, [53, 71, 86, 9, 56, 55], ⟨137, false, (119011/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 79, 82, 6, 40, 113, 13], ⟨67, true, (130371/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 16, 81, 83, 3, 38, 74], ⟨678, true, (131143/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (131143/1000000)⟩, ⟨67, true, (130371/1000000)⟩, ⟨137, false, (119011/200000)⟩, ⟨356, true, (34071/250000)⟩, ⟨468, true, (52633/500000)⟩, ⟨478, true, (51877/500000)⟩, ⟨27, true, (33543/200000)⟩, ⟨26, true, (7487/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨678, true, (131143/1000000)⟩, ⟨67, true, (130371/1000000)⟩, ⟨137, false, (119011/200000)⟩, ⟨356, true, (34071/250000)⟩, ⟨27, true, (33543/200000)⟩, ⟨26, true, (7487/62500)⟩, ⟨456, true, (32133/200000)⟩, ⟨347, true, (38653/250000)⟩, ⟨378, true, (167133/1000000)⟩, ⟨469, false, (38897/62500)⟩, ⟨269, true, (436/3125)⟩, ⟨16, true, (98623/1000000)⟩, ⟨56, false, (11901/20000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (63553/500000)⟩, ⟨169, true, (161189/1000000)⟩, ⟨467, true, (130771/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (29549/250000)⟩, ⟨168, true, (25449/250000)⟩, ⟨178, true, (7097/62500)⟩, ⟨47, true, (52593/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59517/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨135, false, (174737/200000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨345, true, (25263/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 29, 39, 40, 41, 47, 48, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 120] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 48, 54, 16, 26, 11, 78], ⟨17, true, (9773/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [28, 48, 14, 24, 59, 58, 57], ⟨457, true, (118069/1000000)⟩⟩, ⟨.polynomial 38, [83, 43], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 39, [7, 82, 72], ⟨25, true, (70743/200000)⟩⟩, ⟨.polynomial 40, [84, 5, 65], ⟨37, true, (316371/1000000)⟩⟩, ⟨.polynomial 41, [85, 82, 23], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 42, [30, 85, 4], ⟨45, true, (63251/200000)⟩⟩, ⟨.polynomial 43, [86, 8, 58], ⟨56, true, (316371/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (316371/1000000)⟩, ⟨45, true, (63251/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (316371/1000000)⟩, ⟨25, true, (70743/200000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (9773/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [84, 78, 11], ⟨235, true, (80571/250000)⟩⟩, ⟨.polynomial 45, [85, 19, 69], ⟨239, true, (4069/12500)⟩⟩, ⟨.polynomial 46, [82, 80, 16], ⟨245, true, (69333/200000)⟩⟩, ⟨.polynomial 47, [83, 79, 27], ⟨247, true, (316771/1000000)⟩⟩, ⟨.polynomial 1, [19, 71, 66], ⟨349, true, (85153/250000)⟩⟩, ⟨.polynomial 48, [30, 72, 62], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 49, [76, 75, 28], ⟨137, true, (156553/500000)⟩⟩, ⟨.polynomial 50, [77, 33, 37], ⟨138, true, (62573/200000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (62573/200000)⟩, ⟨137, true, (156553/500000)⟩, ⟨359, true, (80571/250000)⟩, ⟨349, true, (85153/250000)⟩, ⟨247, true, (316771/1000000)⟩, ⟨245, true, (69333/200000)⟩, ⟨239, true, (4069/12500)⟩, ⟨235, true, (80571/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [78, 76, 31], ⟨139, true, (347189/1000000)⟩⟩, ⟨.polynomial 52, [25, 76, 64], ⟨389, true, (353133/1000000)⟩⟩, ⟨.polynomial 53, [16, 73, 71], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 54, [74, 73, 32], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [20, 68, 67], ⟨689, true, (317143/1000000)⟩⟩, ⟨.polynomial 2, [104, 46, 103, 102, 66], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 56, [88, 6, 86, 85, 42], ⟨358, true, (144329/1000000)⟩⟩, ⟨.polynomial 4, [86, 83, 9, 85, 56], ⟨356, true, (136977/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (136977/1000000)⟩, ⟨358, true, (144329/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (317143/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (353133/1000000)⟩, ⟨139, true, (347189/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [21, 81, 17, 88, 43], ⟨48, true, (194263/1000000)⟩⟩, ⟨.polynomial 58, [46, 82, 14, 89, 44], ⟨248, true, (141281/1000000)⟩⟩, ⟨.polynomial 6, [91, 83, 90, 7, 45], ⟨148, true, (110713/500000)⟩⟩, ⟨.polynomial 59, [91, 83, 14, 84, 46], ⟨489, true, (16473/125000)⟩⟩, ⟨.polynomial 7, [109, 97, 107, 19, 73], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 60, [92, 86, 6, 10, 57], ⟨345, true, (26103/200000)⟩⟩, ⟨.polynomial 61, [7, 86, 16, 87, 49], ⟨589, true, (141813/1000000)⟩⟩, ⟨.polynomial 8, [113, 11, 109, 104, 68], ⟨14, true, (30819/250000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (30819/250000)⟩, ⟨589, true, (141813/1000000)⟩, ⟨345, true, (26103/200000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (16473/125000)⟩, ⟨148, true, (110713/500000)⟩, ⟨248, true, (141281/1000000)⟩, ⟨48, true, (194263/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [10, 84, 110, 95, 65], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 13, [23, 80, 100, 92, 64], ⟨279, true, (140287/1000000)⟩⟩, ⟨.polynomial 62, [105, 81, 0, 6, 70], ⟨479, true, (47373/500000)⟩⟩, ⟨.polynomial 15, [5, 112, 92, 115, 99, 27, 69], ⟨46, true, (62141/500000)⟩⟩, ⟨.polynomial 63, [93, 31, 13, 60, 100, 115, 55], ⟨78, true, (174029/1000000)⟩⟩, ⟨.polynomial 17, [16, 26, 6, 109, 87, 11, 75], ⟨568, true, (185487/1000000)⟩⟩, ⟨.polynomial 64, [101, 43, 5, 114, 16, 108, 81], ⟨126, true, (59083/500000)⟩⟩, ⟨.polynomial 65, [96, 115, 16, 111, 103, 109, 58], ⟨268, true, (50197/500000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (50197/500000)⟩, ⟨126, true, (59083/500000)⟩, ⟨568, true, (185487/1000000)⟩, ⟨78, true, (174029/1000000)⟩, ⟨46, true, (62141/500000)⟩, ⟨479, true, (47373/500000)⟩, ⟨279, true, (140287/1000000)⟩, ⟨15, true, (21621/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨268, true, (50197/500000)⟩, ⟨126, true, (59083/500000)⟩, ⟨568, true, (185487/1000000)⟩, ⟨78, true, (174029/1000000)⟩, ⟨46, true, (62141/500000)⟩, ⟨479, true, (47373/500000)⟩, ⟨279, true, (140287/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (30819/250000)⟩, ⟨345, true, (26103/200000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (16473/125000)⟩, ⟨148, true, (110713/500000)⟩, ⟨248, true, (141281/1000000)⟩, ⟨48, true, (194263/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (144329/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (317143/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (353133/1000000)⟩, ⟨139, true, (347189/1000000)⟩, ⟨137, true, (156553/500000)⟩, ⟨247, true, (316771/1000000)⟩, ⟨245, true, (69333/200000)⟩, ⟨56, true, (316371/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (70743/200000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (9773/100000)⟩, ⟨137, false, (119011/200000)⟩, ⟨27, true, (33543/200000)⟩, ⟨26, true, (7487/62500)⟩, ⟨469, false, (38897/62500)⟩, ⟨56, false, (11901/20000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨234, true, (29549/250000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨135, false, (174737/200000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 32, 34, 36, 38, 39, 42, 44, 45, 49, 52, 53, 58, 59, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [8, 10, 65, 89, 29, 9, 47], ⟨47, true, (107799/1000000)⟩⟩, ⟨.polynomial 66, [14, 70, 12, 85, 80, 37, 49], ⟨346, true, (61241/500000)⟩⟩, ⟨.polynomial 67, [15, 62, 13, 79, 77, 30, 52], ⟨578, true, (61241/500000)⟩⟩, ⟨.polynomial 68, [70, 25, 19, 68, 76, 67, 40], ⟨178, true, (167289/1000000)⟩⟩, ⟨.polynomial 23, [76, 89, 11, 40, 21, 6, 58], ⟨168, true, (55713/500000)⟩⟩, ⟨.polynomial 69, [43, 63, 28, 25, 88, 16, 53], ⟨347, true, (45537/250000)⟩⟩, ⟨.polynomial 24, [38, 10, 86], ⟨24, true, (168537/500000)⟩⟩, ⟨.polynomial 26, [6, 94, 35], ⟨45, true, (79717/250000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (79717/250000)⟩, ⟨24, true, (168537/500000)⟩, ⟨347, true, (45537/250000)⟩, ⟨168, true, (55713/500000)⟩, ⟨178, true, (167289/1000000)⟩, ⟨578, true, (61241/500000)⟩, ⟨346, true, (61241/500000)⟩, ⟨47, true, (107799/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [92, 86, 23], ⟨235, true, (322977/1000000)⟩⟩, ⟨.polynomial 29, [86, 15, 69], ⟨259, true, (326287/1000000)⟩⟩, ⟨.polynomial 70, [11, 10, 5], ⟨128, true, (164993/500000)⟩⟩, ⟨.polynomial 71, [5, 79, 16], ⟨349, true, (184947/500000)⟩⟩, ⟨.polynomial 30, [22, 80, 72], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 72, [9, 48, 71], ⟨189, true, (189179/500000)⟩⟩, ⟨.polynomial 73, [75, 48], ⟨59, true, (116713/1000000)⟩⟩, ⟨.polynomial 36, [34], ⟨134, false, (695931/1000000)⟩⟩]
def state14 : List Endpoint := [⟨134, false, (695931/1000000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨189, true, (189179/500000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (184947/500000)⟩, ⟨128, true, (164993/500000)⟩, ⟨259, true, (326287/1000000)⟩, ⟨235, true, (322977/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [25], ⟨135, false, (173897/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 97, 21, 49, 43, 99, 90], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [74, 95, 105, 49, 107, 9], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 96, 106, 50, 33, 32, 86], ⟨478, true, (22631/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 20, 105, 52, 12, 44, 87], ⟨456, true, (43367/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 21, 106, 53, 29, 102, 33], ⟨146, true, (192447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 22, 107, 54, 21, 45, 2], ⟨467, true, (35679/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 38, 48, 111, 109, 44, 86], ⟨169, true, (46261/250000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (46261/250000)⟩, ⟨467, true, (35679/250000)⟩, ⟨146, true, (192447/1000000)⟩, ⟨456, true, (43367/250000)⟩, ⟨478, true, (22631/200000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (173897/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [77, 6, 109, 112, 53, 46, 20], ⟨167, true, (71891/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [77, 22, 28, 112, 111, 88, 11], ⟨179, true, (123467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [77, 5, 104, 106, 116, 34, 33], ⟨16, true, (24811/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [78, 6, 105, 107, 106, 17], ⟨269, true, (140401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 33, 34, 51, 110, 101, 48], ⟨378, true, (187031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 47, 1, 29, 53, 96, 95], ⟨456, true, (231/1250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 101, 28, 121, 23, 120], ⟨26, true, (7851/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 95, 53, 12, 122, 58, 121], ⟨27, true, (46721/250000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (46721/250000)⟩, ⟨26, true, (7851/62500)⟩, ⟨456, true, (231/1250)⟩, ⟨378, true, (187031/1000000)⟩, ⟨269, true, (140401/1000000)⟩, ⟨16, true, (24811/250000)⟩, ⟨179, true, (123467/1000000)⟩, ⟨167, true, (71891/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨27, true, (46721/250000)⟩, ⟨26, true, (7851/62500)⟩, ⟨456, true, (231/1250)⟩, ⟨378, true, (187031/1000000)⟩, ⟨269, true, (140401/1000000)⟩, ⟨16, true, (24811/250000)⟩, ⟨179, true, (123467/1000000)⟩, ⟨167, true, (71891/500000)⟩, ⟨169, true, (46261/250000)⟩, ⟨467, true, (35679/250000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (173897/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (184947/500000)⟩, ⟨128, true, (164993/500000)⟩, ⟨347, true, (45537/250000)⟩, ⟨168, true, (55713/500000)⟩, ⟨178, true, (167289/1000000)⟩, ⟨578, true, (61241/500000)⟩, ⟨47, true, (107799/1000000)⟩, ⟨268, true, (50197/500000)⟩, ⟨479, true, (47373/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (30819/250000)⟩, ⟨345, true, (26103/200000)⟩, ⟨148, true, (110713/500000)⟩, ⟨248, true, (141281/1000000)⟩, ⟨689, true, (317143/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨137, true, (156553/500000)⟩, ⟨56, true, (316371/1000000)⟩, ⟨137, false, (119011/200000)⟩, ⟨469, false, (38897/62500)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 19, 20, 21, 26, 27, 28, 29, 31, 32, 37, 39, 40, 41, 44, 45, 50, 51, 54, 57, 62, 65, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 61, 32, 10, 70, 64, 28], ⟨478, true, (22649/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [35, 8, 68, 69, 71, 29, 0], ⟨468, true, (23247/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [45, 10, 68, 70, 71, 17], ⟨356, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [46, 11, 69, 71, 15, 63], ⟨156, false, (77821/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [43, 10, 28, 66, 17, 47], ⟨137, false, (580401/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 11, 29, 67, 3, 24, 35], ⟨678, true, (145701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [41, 62, 30, 15, 32, 11, 89], ⟨17, true, (49237/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 14, 66, 68, 71, 35, 5], ⟨478, true, (23131/200000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (23131/200000)⟩, ⟨17, true, (49237/500000)⟩, ⟨678, true, (145701/1000000)⟩, ⟨137, false, (580401/1000000)⟩, ⟨156, false, (77821/125000)⟩, ⟨356, true, (13707/100000)⟩, ⟨468, true, (23247/200000)⟩, ⟨478, true, (22649/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 28, 29, 69, 41, 13, 90], ⟨67, true, (138899/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [46, 64, 15, 29, 40, 73, 72], ⟨457, true, (15181/125000)⟩⟩, ⟨.polynomial 39, [10, 94, 84], ⟨25, true, (93221/250000)⟩⟩, ⟨.polynomial 40, [96, 2, 78], ⟨37, true, (324899/1000000)⟩⟩, ⟨.polynomial 41, [97, 94, 23], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 43, [97, 4, 72], ⟨56, true, (324899/1000000)⟩⟩, ⟨.polynomial 44, [95, 89, 11], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 45, [96, 19, 81], ⟨239, true, (326401/1000000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (326401/1000000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (324899/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (324899/1000000)⟩, ⟨25, true, (93221/250000)⟩, ⟨457, true, (15181/125000)⟩, ⟨67, true, (138899/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [93, 91, 18], ⟨245, true, (927/2500)⟩⟩, ⟨.polynomial 47, [94, 90, 26], ⟨247, true, (82179/250000)⟩⟩, ⟨.polynomial 74, [91, 41, 12], ⟨278, true, (67819/200000)⟩⟩, ⟨.polynomial 48, [29, 84, 76], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 49, [88, 87, 27], ⟨137, true, (164891/500000)⟩⟩, ⟨.polynomial 50, [89, 32, 40], ⟨138, true, (162937/500000)⟩⟩, ⟨.polynomial 51, [90, 88, 30], ⟨139, true, (92761/250000)⟩⟩, ⟨.polynomial 52, [26, 88, 78], ⟨389, true, (373031/1000000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (373031/1000000)⟩, ⟨139, true, (92761/250000)⟩, ⟨138, true, (162937/500000)⟩, ⟨137, true, (164891/500000)⟩, ⟨359, true, (32307/100000)⟩, ⟨278, true, (67819/200000)⟩, ⟨247, true, (82179/250000)⟩, ⟨245, true, (927/2500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [14, 86, 85], ⟨145, true, (38431/125000)⟩⟩, ⟨.polynomial 54, [87, 49, 31], ⟨149, true, (311213/1000000)⟩⟩, ⟨.polynomial 75, [46, 32, 81], ⟨189, true, (95939/250000)⟩⟩, ⟨.polynomial 55, [21, 83, 82], ⟨689, true, (331701/1000000)⟩⟩, ⟨.polynomial 2, [116, 53, 115, 114, 81], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 76, [108, 105, 13, 58, 74], ⟨234, true, (1973/15625)⟩⟩, ⟨.polynomial 56, [57, 8, 100, 99, 43], ⟨358, true, (2404/15625)⟩⟩, ⟨.polynomial 4, [100, 97, 11, 99, 74], ⟨356, true, (137083/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (137083/1000000)⟩, ⟨358, true, (2404/15625)⟩, ⟨234, true, (1973/15625)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (331701/1000000)⟩, ⟨189, true, (95939/250000)⟩, ⟨149, true, (311213/1000000)⟩, ⟨145, true, (38431/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨356, true, (137083/1000000)⟩, ⟨358, true, (2404/15625)⟩, ⟨234, true, (1973/15625)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (331701/1000000)⟩, ⟨189, true, (95939/250000)⟩, ⟨149, true, (311213/1000000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (373031/1000000)⟩, ⟨139, true, (92761/250000)⟩, ⟨137, true, (164891/500000)⟩, ⟨359, true, (32307/100000)⟩, ⟨278, true, (67819/200000)⟩, ⟨247, true, (82179/250000)⟩, ⟨245, true, (927/2500)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (324899/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (324899/1000000)⟩, ⟨25, true, (93221/250000)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (23131/200000)⟩, ⟨17, true, (49237/500000)⟩, ⟨678, true, (145701/1000000)⟩, ⟨137, false, (580401/1000000)⟩, ⟨27, true, (46721/250000)⟩, ⟨26, true, (7851/62500)⟩, ⟨456, true, (231/1250)⟩, ⟨179, true, (123467/1000000)⟩, ⟨467, true, (35679/250000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (173897/200000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨349, true, (184947/500000)⟩, ⟨128, true, (164993/500000)⟩, ⟨347, true, (45537/250000)⟩, ⟨47, true, (107799/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 32, 33, 34, 38, 41, 43, 44, 46, 48, 49, 50, 54, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [2, 64, 14, 70, 37], ⟨248, true, (15107/100000)⟩⟩, ⟨.polynomial 6, [72, 65, 71, 8, 38], ⟨148, true, (222453/1000000)⟩⟩, ⟨.polynomial 59, [72, 65, 35, 66, 39], ⟨489, true, (140683/1000000)⟩⟩, ⟨.polynomial 7, [89, 77, 87, 18, 56], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 60, [73, 68, 5, 11, 42], ⟨345, true, (134627/1000000)⟩⟩, ⟨.polynomial 61, [6, 68, 16, 69, 42], ⟨589, true, (36237/250000)⟩⟩, ⟨.polynomial 8, [93, 12, 89, 84, 52], ⟨14, true, (24897/200000)⟩⟩, ⟨.polynomial 77, [94, 12, 90, 41, 53], ⟨18, true, (1887/15625)⟩⟩]
def state21 : List Endpoint := [⟨18, true, (1887/15625)⟩, ⟨14, true, (24897/200000)⟩, ⟨589, true, (36237/250000)⟩, ⟨345, true, (134627/1000000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (140683/1000000)⟩, ⟨148, true, (222453/1000000)⟩, ⟨248, true, (15107/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [11, 68, 91, 77, 51], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 78, [89, 64, 21, 74, 51], ⟨279, true, (71431/500000)⟩⟩, ⟨.polynomial 62, [86, 65, 0, 7, 55], ⟨479, true, (12073/125000)⟩⟩, ⟨.polynomial 15, [6, 93, 75, 96, 81, 27, 55], ⟨46, true, (15899/125000)⟩⟩, ⟨.polynomial 63, [76, 30, 13, 48, 82, 96, 49], ⟨78, true, (181209/1000000)⟩⟩, ⟨.polynomial 17, [17, 27, 7, 90, 71, 12, 60], ⟨568, true, (20383/100000)⟩⟩, ⟨.polynomial 64, [83, 40, 5, 95, 17, 89, 65], ⟨126, true, (30699/250000)⟩⟩, ⟨.polynomial 65, [79, 96, 16, 92, 85, 90, 52], ⟨268, true, (103289/1000000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (103289/1000000)⟩, ⟨126, true, (30699/250000)⟩, ⟨568, true, (20383/100000)⟩, ⟨78, true, (181209/1000000)⟩, ⟨46, true, (15899/125000)⟩, ⟨479, true, (12073/125000)⟩, ⟨279, true, (71431/500000)⟩, ⟨15, true, (10811/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [15, 82, 13, 97, 92, 46, 61], ⟨346, true, (127141/1000000)⟩⟩, ⟨.polynomial 79, [103, 79, 8, 52, 20, 37, 48], ⟨47, true, (55989/500000)⟩⟩, ⟨.polynomial 67, [17, 75, 15, 92, 90, 38, 65], ⟨578, true, (127141/1000000)⟩⟩, ⟨.polynomial 68, [83, 29, 20, 81, 89, 80, 56], ⟨178, true, (43813/250000)⟩⟩, ⟨.polynomial 23, [89, 102, 11, 50, 23, 6, 71], ⟨168, true, (114123/1000000)⟩⟩, ⟨.polynomial 69, [23, 76, 34, 29, 101, 18, 66], ⟨347, true, (39623/200000)⟩⟩, ⟨.polynomial 24, [48, 10, 99], ⟨24, true, (21613/62500)⟩⟩, ⟨.polynomial 80, [108, 11, 6], ⟨34, true, (347333/1000000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (347333/1000000)⟩, ⟨24, true, (21613/62500)⟩, ⟨347, true, (39623/200000)⟩, ⟨168, true, (114123/1000000)⟩, ⟨178, true, (43813/250000)⟩, ⟨578, true, (127141/1000000)⟩, ⟨47, true, (55989/500000)⟩, ⟨346, true, (127141/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [105, 99, 24], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 29, [99, 15, 82], ⟨259, true, (164431/500000)⟩⟩, ⟨.polynomial 70, [11, 10, 5], ⟨128, true, (21263/62500)⟩⟩, ⟨.polynomial 81, [100, 11, 50], ⟨278, true, (34199/100000)⟩⟩, ⟨.polynomial 71, [6, 93, 17], ⟨349, true, (387699/1000000)⟩⟩, ⟨.polynomial 30, [25, 94, 86], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 82, [59, 19, 86], ⟨469, true, (3323/10000)⟩⟩, ⟨.polynomial 72, [11, 59, 86], ⟨189, true, (391719/1000000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (391719/1000000)⟩, ⟨469, true, (3323/10000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (387699/1000000)⟩, ⟨278, true, (34199/100000)⟩, ⟨128, true, (21263/62500)⟩, ⟨259, true, (164431/500000)⟩, ⟨235, true, (323083/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 83, [23], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 36, [40], ⟨134, false, (86569/125000)⟩⟩, ⟨.polynomial 37, [29], ⟨135, false, (865373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 112, 23, 61, 52, 114, 105], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 110, 120, 61, 122, 11], ⟨357, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 21, 119, 63, 30, 115, 35], ⟨146, true, (38883/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 22, 120, 64, 20, 51, 59], ⟨467, true, (73919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 39, 55, 124, 122, 48, 99], ⟨169, true, (49099/250000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (49099/250000)⟩, ⟨467, true, (73919/500000)⟩, ⟨146, true, (38883/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (865373/1000000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨169, true, (49099/250000)⟩, ⟨467, true, (73919/500000)⟩, ⟨146, true, (38883/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (865373/1000000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨189, true, (391719/1000000)⟩, ⟨469, true, (3323/10000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (387699/1000000)⟩, ⟨278, true, (34199/100000)⟩, ⟨128, true, (21263/62500)⟩, ⟨259, true, (164431/500000)⟩, ⟨34, true, (347333/1000000)⟩, ⟨24, true, (21613/62500)⟩, ⟨347, true, (39623/200000)⟩, ⟨168, true, (114123/1000000)⟩, ⟨178, true, (43813/250000)⟩, ⟨578, true, (127141/1000000)⟩, ⟨47, true, (55989/500000)⟩, ⟨346, true, (127141/1000000)⟩, ⟨268, true, (103289/1000000)⟩, ⟨78, true, (181209/1000000)⟩, ⟨479, true, (12073/125000)⟩, ⟨279, true, (71431/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (1887/15625)⟩, ⟨14, true, (24897/200000)⟩, ⟨345, true, (134627/1000000)⟩, ⟨148, true, (222453/1000000)⟩, ⟨248, true, (15107/100000)⟩, ⟨689, true, (331701/1000000)⟩, ⟨389, true, (373031/1000000)⟩, ⟨137, true, (164891/500000)⟩, ⟨247, true, (82179/250000)⟩, ⟨245, true, (927/2500)⟩, ⟨56, true, (324899/1000000)⟩, ⟨25, true, (93221/250000)⟩, ⟨478, true, (23131/200000)⟩, ⟨17, true, (49237/500000)⟩, ⟨137, false, (580401/1000000)⟩, ⟨456, true, (231/1250)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 35, 38, 39, 44, 48, 50, 53, 54, 56, 59, 61, 62, 64, 67, 72, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 4, 89, 92, 41, 35, 19], ⟨167, true, (37067/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 21, 25, 92, 91, 68, 9], ⟨179, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [58, 45, 84, 86, 96, 31, 29], ⟨16, true, (99411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [59, 46, 85, 87, 86, 17], ⟨269, true, (28151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 13, 0, 88, 90, 81, 38], ⟨368, true, (61359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 30, 31, 41, 91, 82, 39], ⟨378, true, (4951/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 39, 2, 29, 43, 77, 76], ⟨456, true, (3963/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 69, 33, 19, 44, 78, 77], ⟨457, true, (122481/1000000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (122481/1000000)⟩, ⟨456, true, (3963/20000)⟩, ⟨378, true, (4951/25000)⟩, ⟨368, true, (61359/500000)⟩, ⟨269, true, (28151/200000)⟩, ⟨16, true, (99411/1000000)⟩, ⟨179, true, (124893/1000000)⟩, ⟨167, true, (37067/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 10, 83, 30, 103, 24, 102], ⟨26, true, (31737/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 77, 44, 12, 104, 48, 103], ⟨27, true, (9983/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [52, 9, 84, 85, 87, 41, 50], ⟨468, true, (29343/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 11, 84, 86, 87, 21], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 74, 84, 6, 19, 40, 102], ⟨17, true, (989/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [60, 11, 38, 82, 19, 64], ⟨137, false, (575913/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 12, 39, 83, 3, 32, 47], ⟨678, true, (37497/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 34, 35, 83, 53, 12, 104], ⟨67, true, (1429/10000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (1429/10000)⟩, ⟨678, true, (37497/250000)⟩, ⟨137, false, (575913/1000000)⟩, ⟨17, true, (989/10000)⟩, ⟨356, true, (27417/200000)⟩, ⟨468, true, (29343/250000)⟩, ⟨27, true, (9983/50000)⟩, ⟨26, true, (31737/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [6, 107, 97], ⟨25, true, (19283/50000)⟩⟩, ⟨.polynomial 40, [109, 1, 91], ⟨37, true, (3289/10000)⟩⟩, ⟨.polynomial 42, [39, 109, 10], ⟨45, true, (327459/1000000)⟩⟩, ⟨.polynomial 43, [110, 3, 85], ⟨56, true, (3289/10000)⟩⟩, ⟨.polynomial 45, [108, 16, 93], ⟨239, true, (65351/200000)⟩⟩, ⟨.polynomial 46, [105, 103, 14], ⟨245, true, (7683/20000)⟩⟩, ⟨.polynomial 47, [106, 102, 23], ⟨247, true, (166919/500000)⟩⟩, ⟨.polynomial 74, [103, 46, 8], ⟨278, true, (346277/1000000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (346277/1000000)⟩, ⟨247, true, (166919/500000)⟩, ⟨245, true, (7683/20000)⟩, ⟨239, true, (65351/200000)⟩, ⟨56, true, (3289/10000)⟩, ⟨45, true, (327459/1000000)⟩, ⟨37, true, (3289/10000)⟩, ⟨25, true, (19283/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [27, 96, 88], ⟨359, true, (64617/200000)⟩⟩, ⟨.polynomial 49, [100, 99, 24], ⟨137, true, (83567/250000)⟩⟩, ⟨.polynomial 50, [101, 21, 44], ⟨138, true, (329841/1000000)⟩⟩, ⟨.polynomial 51, [102, 100, 27], ⟨139, true, (95599/250000)⟩⟩, ⟨.polynomial 52, [22, 100, 90], ⟨389, true, (9601/25000)⟩⟩, ⟨.polynomial 53, [21, 98, 97], ⟨145, true, (308481/1000000)⟩⟩, ⟨.polynomial 54, [99, 55, 28], ⟨149, true, (314477/1000000)⟩⟩, ⟨.polynomial 75, [50, 29, 93], ⟨189, true, (78629/200000)⟩⟩]
def state29 : List Endpoint := [⟨189, true, (78629/200000)⟩, ⟨149, true, (314477/1000000)⟩, ⟨145, true, (308481/1000000)⟩, ⟨389, true, (9601/25000)⟩, ⟨139, true, (95599/250000)⟩, ⟨138, true, (329841/1000000)⟩, ⟨137, true, (83567/250000)⟩, ⟨359, true, (64617/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨189, true, (78629/200000)⟩, ⟨149, true, (314477/1000000)⟩, ⟨145, true, (308481/1000000)⟩, ⟨389, true, (9601/25000)⟩, ⟨139, true, (95599/250000)⟩, ⟨138, true, (329841/1000000)⟩, ⟨137, true, (83567/250000)⟩, ⟨359, true, (64617/200000)⟩, ⟨278, true, (346277/1000000)⟩, ⟨247, true, (166919/500000)⟩, ⟨245, true, (7683/20000)⟩, ⟨239, true, (65351/200000)⟩, ⟨56, true, (3289/10000)⟩, ⟨45, true, (327459/1000000)⟩, ⟨37, true, (3289/10000)⟩, ⟨25, true, (19283/50000)⟩, ⟨678, true, (37497/250000)⟩, ⟨137, false, (575913/1000000)⟩, ⟨17, true, (989/10000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (9983/50000)⟩, ⟨26, true, (31737/250000)⟩, ⟨457, true, (122481/1000000)⟩, ⟨456, true, (3963/20000)⟩, ⟨368, true, (61359/500000)⟩, ⟨179, true, (124893/1000000)⟩, ⟨467, true, (73919/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (865373/1000000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨349, true, (387699/1000000)⟩, ⟨128, true, (21263/62500)⟩, ⟨34, true, (347333/1000000)⟩, ⟨347, true, (39623/200000)⟩, ⟨47, true, (55989/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (134627/1000000)⟩, ⟨248, true, (15107/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (403993/1000000)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 33, 35, 37, 38, 39, 43, 45, 47, 49, 53, 59, 62, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [16, 58, 57], ⟨689, true, (83997/250000)⟩⟩, ⟨.polynomial 76, [82, 79, 12, 39, 49], ⟨234, true, (129979/1000000)⟩⟩, ⟨.polynomial 56, [39, 7, 74, 73, 31], ⟨358, true, (157313/1000000)⟩⟩, ⟨.polynomial 57, [36, 69, 16, 75, 43], ⟨48, true, (205083/1000000)⟩⟩, ⟨.polynomial 58, [2, 70, 14, 76, 44], ⟨248, true, (78127/500000)⟩⟩, ⟨.polynomial 6, [78, 71, 77, 7, 45], ⟨148, true, (222767/1000000)⟩⟩, ⟨.polynomial 59, [78, 71, 37, 72, 46], ⟨489, true, (73047/500000)⟩⟩, ⟨.polynomial 60, [78, 73, 4, 9, 48], ⟨345, true, (68051/500000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (68051/500000)⟩, ⟨489, true, (73047/500000)⟩, ⟨148, true, (222767/1000000)⟩, ⟨248, true, (78127/500000)⟩, ⟨48, true, (205083/1000000)⟩, ⟨358, true, (157313/1000000)⟩, ⟨234, true, (129979/1000000)⟩, ⟨689, true, (83997/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [5, 73, 15, 74, 48], ⟨589, true, (146003/1000000)⟩⟩, ⟨.polynomial 8, [98, 10, 94, 89, 58], ⟨14, true, (125037/1000000)⟩⟩, ⟨.polynomial 77, [99, 10, 95, 42, 59], ⟨18, true, (62043/500000)⟩⟩, ⟨.polynomial 78, [93, 68, 19, 78, 56], ⟨279, true, (72261/500000)⟩⟩, ⟨.polynomial 62, [90, 69, 0, 5, 60], ⟨479, true, (97743/1000000)⟩⟩, ⟨.polynomial 15, [5, 97, 79, 100, 85, 25, 60], ⟨46, true, (128453/1000000)⟩⟩, ⟨.polynomial 63, [80, 28, 11, 49, 86, 100, 54], ⟨78, true, (185791/1000000)⟩⟩, ⟨.polynomial 17, [14, 25, 6, 94, 75, 10, 65], ⟨568, true, (8501/40000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (8501/40000)⟩, ⟨78, true, (185791/1000000)⟩, ⟨46, true, (128453/1000000)⟩, ⟨479, true, (97743/1000000)⟩, ⟨279, true, (72261/500000)⟩, ⟨18, true, (62043/500000)⟩, ⟨14, true, (125037/1000000)⟩, ⟨589, true, (146003/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [87, 37, 52, 99, 46, 93, 70], ⟨126, true, (24771/200000)⟩⟩, ⟨.polynomial 65, [83, 100, 14, 96, 89, 94, 57], ⟨268, true, (5217/50000)⟩⟩, ⟨.polynomial 84, [30, 22, 78, 48, 57, 88, 46], ⟨69, true, (96367/500000)⟩⟩, ⟨.polynomial 66, [14, 87, 12, 102, 97, 43, 67], ⟨346, true, (129271/1000000)⟩⟩, ⟨.polynomial 79, [108, 84, 56, 54, 50, 42, 48], ⟨47, true, (57317/500000)⟩⟩, ⟨.polynomial 67, [16, 80, 14, 97, 95, 43, 71], ⟨578, true, (129083/1000000)⟩⟩, ⟨.polynomial 68, [88, 28, 19, 86, 94, 85, 62], ⟨178, true, (88833/500000)⟩⟩, ⟨.polynomial 23, [94, 107, 59, 47, 53, 7, 77], ⟨168, true, (28839/250000)⟩⟩]
def state32 : List Endpoint := [⟨168, true, (28839/250000)⟩, ⟨178, true, (88833/500000)⟩, ⟨578, true, (129083/1000000)⟩, ⟨47, true, (57317/500000)⟩, ⟨346, true, (129271/1000000)⟩, ⟨69, true, (96367/500000)⟩, ⟨268, true, (5217/50000)⟩, ⟨126, true, (24771/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [22, 81, 33, 27, 106, 17, 72], ⟨347, true, (41321/200000)⟩⟩, ⟨.polynomial 24, [46, 11, 104], ⟨24, true, (348401/1000000)⟩⟩, ⟨.polynomial 80, [113, 12, 6], ⟨34, true, (87681/250000)⟩⟩, ⟨.polynomial 29, [103, 15, 86], ⟨259, true, (165261/500000)⟩⟩, ⟨.polynomial 70, [11, 10, 4], ⟨128, true, (343551/1000000)⟩⟩, ⟨.polynomial 81, [104, 11, 45], ⟨278, true, (5427/15625)⟩⟩, ⟨.polynomial 71, [5, 97, 17], ⟨349, true, (99337/250000)⟩⟩, ⟨.polynomial 82, [57, 18, 89], ⟨469, true, (338581/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (338581/1000000)⟩, ⟨349, true, (99337/250000)⟩, ⟨278, true, (5427/15625)⟩, ⟨128, true, (343551/1000000)⟩, ⟨259, true, (165261/500000)⟩, ⟨34, true, (87681/250000)⟩, ⟨24, true, (348401/1000000)⟩, ⟨347, true, (41321/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 72, [9, 57, 89], ⟨189, true, (395559/1000000)⟩⟩, ⟨.polynomial 36, [35], ⟨134, false, (691519/1000000)⟩⟩, ⟨.polynomial 37, [26], ⟨135, false, (431949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 111, 121, 55, 31, 30, 101], ⟨478, true, (14579/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 18, 120, 57, 26, 116, 30], ⟨146, true, (48763/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 19, 121, 58, 16, 46, 1], ⟨467, true, (150531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 57, 50, 125, 123, 42, 100], ⟨169, true, (201943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [92, 63, 123, 126, 57, 45, 16], ⟨167, true, (149671/1000000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (149671/1000000)⟩, ⟨169, true, (201943/1000000)⟩, ⟨467, true, (150531/1000000)⟩, ⟨146, true, (48763/250000)⟩, ⟨478, true, (14579/125000)⟩, ⟨135, false, (431949/500000)⟩, ⟨134, false, (691519/1000000)⟩, ⟨189, true, (395559/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨167, true, (149671/1000000)⟩, ⟨169, true, (201943/1000000)⟩, ⟨467, true, (150531/1000000)⟩, ⟨146, true, (48763/250000)⟩, ⟨478, true, (14579/125000)⟩, ⟨135, false, (431949/500000)⟩, ⟨134, false, (691519/1000000)⟩, ⟨189, true, (395559/1000000)⟩, ⟨469, true, (338581/1000000)⟩, ⟨349, true, (99337/250000)⟩, ⟨278, true, (5427/15625)⟩, ⟨128, true, (343551/1000000)⟩, ⟨259, true, (165261/500000)⟩, ⟨34, true, (87681/250000)⟩, ⟨24, true, (348401/1000000)⟩, ⟨347, true, (41321/200000)⟩, ⟨168, true, (28839/250000)⟩, ⟨178, true, (88833/500000)⟩, ⟨578, true, (129083/1000000)⟩, ⟨47, true, (57317/500000)⟩, ⟨346, true, (129271/1000000)⟩, ⟨69, true, (96367/500000)⟩, ⟨268, true, (5217/50000)⟩, ⟨78, true, (185791/1000000)⟩, ⟨479, true, (97743/1000000)⟩, ⟨279, true, (72261/500000)⟩, ⟨18, true, (62043/500000)⟩, ⟨14, true, (125037/1000000)⟩, ⟨345, true, (68051/500000)⟩, ⟨148, true, (222767/1000000)⟩, ⟨248, true, (78127/500000)⟩, ⟨689, true, (83997/250000)⟩, ⟨389, true, (9601/25000)⟩, ⟨137, true, (83567/250000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (166919/500000)⟩, ⟨245, true, (7683/20000)⟩, ⟨56, true, (3289/10000)⟩, ⟨25, true, (19283/50000)⟩, ⟨137, false, (575913/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨456, true, (3963/20000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 32, 34, 35, 39, 43, 46, 47, 49, 50, 52, 55, 57, 59, 63, 67, 70, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 18, 23, 91, 90, 67, 7], ⟨179, true, (125303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 42, 83, 85, 95, 28, 45], ⟨16, true, (99487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 43, 84, 86, 85, 14], ⟨269, true, (140983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 11, 0, 87, 89, 80, 35], ⟨368, true, (61943/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 28, 29, 39, 90, 81, 36], ⟨378, true, (203871/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 36, 2, 27, 41, 76, 75], ⟨456, true, (204627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 68, 31, 16, 42, 77, 76], ⟨457, true, (61949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 10, 82, 27, 102, 21, 101], ⟨26, true, (127347/1000000)⟩⟩]
def state35 : List Endpoint := [⟨26, true, (127347/1000000)⟩, ⟨457, true, (61949/500000)⟩, ⟨456, true, (204627/1000000)⟩, ⟨378, true, (203871/1000000)⟩, ⟨368, true, (61943/500000)⟩, ⟨269, true, (140983/1000000)⟩, ⟨16, true, (99487/1000000)⟩, ⟨179, true, (125303/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 76, 41, 50, 103, 46, 102], ⟨27, true, (103119/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [48, 9, 83, 84, 86, 38, 13], ⟨468, true, (117771/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [60, 72, 82, 5, 53, 36, 100], ⟨17, true, (24839/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 10, 35, 80, 1, 27, 42], ⟨678, true, (30307/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 29, 30, 80, 49, 10, 101], ⟨67, true, (18057/125000)⟩⟩, ⟨.polynomial 39, [4, 104, 94], ⟨25, true, (196119/500000)⟩⟩, ⟨.polynomial 40, [106, 1, 88], ⟨37, true, (41307/125000)⟩⟩, ⟨.polynomial 42, [34, 106, 8], ⟨45, true, (82883/250000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (82883/250000)⟩, ⟨37, true, (41307/125000)⟩, ⟨25, true, (196119/500000)⟩, ⟨67, true, (18057/125000)⟩, ⟨678, true, (30307/200000)⟩, ⟨17, true, (24839/250000)⟩, ⟨468, true, (117771/1000000)⟩, ⟨27, true, (103119/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [107, 3, 82], ⟨56, true, (41307/125000)⟩⟩, ⟨.polynomial 45, [105, 14, 90], ⟨239, true, (326983/1000000)⟩⟩, ⟨.polynomial 46, [102, 100, 12], ⟨245, true, (390627/1000000)⟩⟩, ⟨.polynomial 47, [103, 99, 21], ⟨247, true, (336531/1000000)⟩⟩, ⟨.polynomial 74, [100, 42, 8], ⟨278, true, (2791/8000)⟩⟩, ⟨.polynomial 49, [96, 95, 21], ⟨137, true, (335671/1000000)⟩⟩, ⟨.polynomial 50, [97, 18, 38], ⟨138, true, (166121/500000)⟩⟩, ⟨.polynomial 51, [98, 96, 24], ⟨139, true, (387943/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (387943/1000000)⟩, ⟨138, true, (166121/500000)⟩, ⟨137, true, (335671/1000000)⟩, ⟨278, true, (2791/8000)⟩, ⟨247, true, (336531/1000000)⟩, ⟨245, true, (390627/1000000)⟩, ⟨239, true, (326983/1000000)⟩, ⟨56, true, (41307/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [19, 96, 86], ⟨389, true, (389871/1000000)⟩⟩, ⟨.polynomial 53, [18, 94, 93], ⟨145, true, (154949/500000)⟩⟩, ⟨.polynomial 54, [95, 50, 25], ⟨149, true, (158023/500000)⟩⟩, ⟨.polynomial 85, [95, 93, 27], ⟨156, true, (335671/1000000)⟩⟩, ⟨.polynomial 75, [45, 27, 90], ⟨189, true, (395969/1000000)⟩⟩, ⟨.polynomial 55, [17, 92, 91], ⟨689, true, (67507/200000)⟩⟩, ⟨.polynomial 76, [116, 113, 12, 60, 83], ⟨234, true, (8247/62500)⟩⟩, ⟨.polynomial 56, [59, 8, 108, 107, 37], ⟨358, true, (39681/250000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (39681/250000)⟩, ⟨234, true, (8247/62500)⟩, ⟨689, true, (67507/200000)⟩, ⟨189, true, (395969/1000000)⟩, ⟨156, true, (335671/1000000)⟩, ⟨149, true, (158023/500000)⟩, ⟨145, true, (154949/500000)⟩, ⟨389, true, (389871/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨358, true, (39681/250000)⟩, ⟨234, true, (8247/62500)⟩, ⟨689, true, (67507/200000)⟩, ⟨189, true, (395969/1000000)⟩, ⟨156, true, (335671/1000000)⟩, ⟨149, true, (158023/500000)⟩, ⟨145, true, (154949/500000)⟩, ⟨389, true, (389871/1000000)⟩, ⟨139, true, (387943/1000000)⟩, ⟨137, true, (335671/1000000)⟩, ⟨278, true, (2791/8000)⟩, ⟨247, true, (336531/1000000)⟩, ⟨245, true, (390627/1000000)⟩, ⟨56, true, (41307/125000)⟩, ⟨45, true, (82883/250000)⟩, ⟨37, true, (41307/125000)⟩, ⟨25, true, (196119/500000)⟩, ⟨678, true, (30307/200000)⟩, ⟨17, true, (24839/250000)⟩, ⟨27, true, (103119/500000)⟩, ⟨26, true, (127347/1000000)⟩, ⟨457, true, (61949/500000)⟩, ⟨456, true, (204627/1000000)⟩, ⟨368, true, (61943/500000)⟩, ⟨179, true, (125303/1000000)⟩, ⟨467, true, (150531/1000000)⟩, ⟨135, false, (431949/500000)⟩, ⟨349, true, (99337/250000)⟩, ⟨128, true, (343551/1000000)⟩, ⟨34, true, (87681/250000)⟩, ⟨347, true, (41321/200000)⟩, ⟨47, true, (57317/500000)⟩, ⟨69, true, (96367/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 31, 34, 37, 41, 43, 45, 47, 51, 53, 66, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [29, 64, 14, 70, 39], ⟨48, true, (25919/125000)⟩⟩, ⟨.polynomial 58, [2, 65, 13, 71, 40], ⟨248, true, (158823/1000000)⟩⟩, ⟨.polynomial 6, [73, 66, 72, 8, 41], ⟨148, true, (111599/500000)⟩⟩, ⟨.polynomial 59, [73, 66, 30, 67, 42], ⟨489, true, (149027/1000000)⟩⟩, ⟨.polynomial 60, [73, 68, 4, 10, 44], ⟨345, true, (136897/1000000)⟩⟩, ⟨.polynomial 61, [5, 68, 38, 69, 44], ⟨589, true, (2288/15625)⟩⟩, ⟨.polynomial 8, [93, 11, 89, 84, 53], ⟨14, true, (62651/500000)⟩⟩, ⟨.polynomial 77, [94, 10, 90, 35, 54], ⟨18, true, (125129/1000000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (125129/1000000)⟩, ⟨14, true, (62651/500000)⟩, ⟨589, true, (2288/15625)⟩, ⟨345, true, (136897/1000000)⟩, ⟨489, true, (149027/1000000)⟩, ⟨148, true, (111599/500000)⟩, ⟨248, true, (158823/1000000)⟩, ⟨48, true, (25919/125000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 78, [88, 63, 18, 73, 52], ⟨279, true, (145123/1000000)⟩⟩, ⟨.polynomial 62, [85, 64, 0, 5, 55], ⟨479, true, (98329/1000000)⟩⟩, ⟨.polynomial 86, [8, 42, 6, 30, 86, 92, 56], ⟨46, true, (32559/250000)⟩⟩, ⟨.polynomial 63, [75, 26, 11, 42, 81, 95, 50], ⟨78, true, (94079/500000)⟩⟩, ⟨.polynomial 17, [14, 24, 6, 89, 70, 10, 60], ⟨568, true, (216561/1000000)⟩⟩, ⟨.polynomial 64, [82, 33, 50, 94, 49, 88, 65], ⟨126, true, (31043/250000)⟩⟩, ⟨.polynomial 65, [78, 95, 14, 91, 84, 89, 53], ⟨268, true, (104769/1000000)⟩⟩, ⟨.polynomial 84, [28, 23, 73, 51, 53, 83, 41], ⟨69, true, (195873/1000000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (195873/1000000)⟩, ⟨268, true, (104769/1000000)⟩, ⟨126, true, (31043/250000)⟩, ⟨568, true, (216561/1000000)⟩, ⟨78, true, (94079/500000)⟩, ⟨46, true, (32559/250000)⟩, ⟨479, true, (98329/1000000)⟩, ⟨279, true, (145123/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [14, 82, 12, 97, 92, 39, 62], ⟨346, true, (6539/50000)⟩⟩, ⟨.polynomial 79, [103, 79, 54, 47, 53, 38, 43], ⟨47, true, (11607/100000)⟩⟩, ⟨.polynomial 67, [16, 75, 14, 92, 90, 39, 66], ⟨578, true, (130789/1000000)⟩⟩, ⟨.polynomial 68, [83, 28, 19, 81, 89, 80, 58], ⟨178, true, (89261/500000)⟩⟩, ⟨.polynomial 23, [89, 102, 57, 43, 56, 7, 72], ⟨168, true, (29/250)⟩⟩, ⟨.polynomial 69, [22, 76, 32, 28, 101, 17, 67], ⟨347, true, (6599/31250)⟩⟩, ⟨.polynomial 24, [42, 11, 99], ⟨24, true, (350583/1000000)⟩⟩, ⟨.polynomial 80, [108, 12, 6], ⟨34, true, (11063/31250)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (11063/31250)⟩, ⟨24, true, (350583/1000000)⟩, ⟨347, true, (6599/31250)⟩, ⟨168, true, (29/250)⟩, ⟨178, true, (89261/500000)⟩, ⟨578, true, (130789/1000000)⟩, ⟨47, true, (11607/100000)⟩, ⟨346, true, (6539/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [98, 15, 81], ⟨259, true, (331123/1000000)⟩⟩, ⟨.polynomial 70, [11, 10, 4], ⟨128, true, (344941/1000000)⟩⟩, ⟨.polynomial 81, [99, 11, 43], ⟨278, true, (43663/125000)⟩⟩, ⟨.polynomial 71, [5, 92, 17], ⟨349, true, (402497/1000000)⟩⟩, ⟨.polynomial 82, [53, 18, 84], ⟨469, true, (17093/50000)⟩⟩, ⟨.polynomial 72, [9, 53, 84], ⟨189, true, (15873/40000)⟩⟩, ⟨.polynomial 36, [36], ⟨134, false, (345051/500000)⟩⟩, ⟨.polynomial 37, [26], ⟨135, false, (863103/1000000)⟩⟩]
def state42 : List Endpoint := [⟨135, false, (863103/1000000)⟩, ⟨134, false, (345051/500000)⟩, ⟨189, true, (15873/40000)⟩, ⟨469, true, (17093/50000)⟩, ⟨349, true, (402497/1000000)⟩, ⟨278, true, (43663/125000)⟩, ⟨128, true, (344941/1000000)⟩, ⟨259, true, (331123/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [86, 106, 116, 51, 31, 30, 96], ⟨478, true, (29321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 18, 115, 53, 26, 111, 30], ⟨146, true, (195379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 19, 116, 54, 16, 45, 1], ⟨467, true, (75999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 69, 48, 120, 118, 43, 95], ⟨169, true, (204557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 59, 118, 121, 54, 45, 16], ⟨167, true, (30069/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 18, 25, 121, 120, 97, 7], ⟨179, true, (125439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [87, 60, 113, 115, 125, 31, 75], ⟨16, true, (24881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 61, 114, 116, 115, 14], ⟨269, true, (70533/500000)⟩⟩]
def state43 : List Endpoint := [⟨269, true, (70533/500000)⟩, ⟨16, true, (24881/250000)⟩, ⟨179, true, (125439/1000000)⟩, ⟨167, true, (30069/200000)⟩, ⟨169, true, (204557/1000000)⟩, ⟨467, true, (75999/500000)⟩, ⟨146, true, (195379/1000000)⟩, ⟨478, true, (29321/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨269, true, (70533/500000)⟩, ⟨16, true, (24881/250000)⟩, ⟨179, true, (125439/1000000)⟩, ⟨167, true, (30069/200000)⟩, ⟨169, true, (204557/1000000)⟩, ⟨467, true, (75999/500000)⟩, ⟨146, true, (195379/1000000)⟩, ⟨135, false, (863103/1000000)⟩, ⟨134, false, (345051/500000)⟩, ⟨469, true, (17093/50000)⟩, ⟨349, true, (402497/1000000)⟩, ⟨278, true, (43663/125000)⟩, ⟨128, true, (344941/1000000)⟩, ⟨34, true, (11063/31250)⟩, ⟨24, true, (350583/1000000)⟩, ⟨347, true, (6599/31250)⟩, ⟨168, true, (29/250)⟩, ⟨178, true, (89261/500000)⟩, ⟨578, true, (130789/1000000)⟩, ⟨47, true, (11607/100000)⟩, ⟨346, true, (6539/50000)⟩, ⟨69, true, (195873/1000000)⟩, ⟨268, true, (104769/1000000)⟩, ⟨479, true, (98329/1000000)⟩, ⟨279, true, (145123/1000000)⟩, ⟨18, true, (125129/1000000)⟩, ⟨345, true, (136897/1000000)⟩, ⟨489, true, (149027/1000000)⟩, ⟨148, true, (111599/500000)⟩, ⟨248, true, (158823/1000000)⟩, ⟨689, true, (67507/200000)⟩, ⟨156, true, (335671/1000000)⟩, ⟨389, true, (389871/1000000)⟩, ⟨137, true, (335671/1000000)⟩, ⟨247, true, (336531/1000000)⟩, ⟨245, true, (390627/1000000)⟩, ⟨56, true, (41307/125000)⟩, ⟨25, true, (196119/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 35, 36, 37, 38, 42, 44, 47, 49, 51, 52, 53, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 9, 0, 82, 84, 75, 32], ⟨368, true, (24901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 24, 25, 35, 85, 76, 33], ⟨378, true, (41401/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 32, 2, 24, 37, 71, 70], ⟨456, true, (51909/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 63, 27, 14, 38, 72, 71], ⟨457, true, (24917/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 10, 77, 24, 97, 18, 96], ⟨26, true, (3991/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 36, 78, 44, 49, 52], ⟨456, false, (10217/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 72, 39, 46, 99, 43, 98], ⟨27, true, (209377/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 11, 78, 80, 82, 35, 34], ⟨468, true, (118099/1000000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (118099/1000000)⟩, ⟨27, true, (209377/1000000)⟩, ⟨456, false, (10217/25000)⟩, ⟨26, true, (3991/31250)⟩, ⟨457, true, (24917/200000)⟩, ⟨456, true, (51909/250000)⟩, ⟨378, true, (41401/200000)⟩, ⟨368, true, (24901/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 68, 78, 6, 49, 33, 96], ⟨17, true, (199/2000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 11, 32, 76, 1, 25, 39], ⟨678, true, (152257/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 27, 28, 76, 46, 11, 97], ⟨67, true, (145053/1000000)⟩⟩, ⟨.polynomial 39, [4, 100, 90], ⟨25, true, (395377/1000000)⟩⟩, ⟨.polynomial 40, [102, 1, 84], ⟨37, true, (331053/1000000)⟩⟩, ⟨.polynomial 42, [32, 102, 9], ⟨45, true, (66731/200000)⟩⟩, ⟨.polynomial 43, [103, 3, 78], ⟨56, true, (331053/1000000)⟩⟩, ⟨.polynomial 45, [101, 15, 86], ⟨239, true, (163533/500000)⟩⟩]
def state45 : List Endpoint := [⟨239, true, (163533/500000)⟩, ⟨56, true, (331053/1000000)⟩, ⟨45, true, (66731/200000)⟩, ⟨37, true, (331053/1000000)⟩, ⟨25, true, (395377/1000000)⟩, ⟨67, true, (145053/1000000)⟩, ⟨678, true, (152257/1000000)⟩, ⟨17, true, (199/2000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [98, 96, 13], ⟨245, true, (98409/250000)⟩⟩, ⟨.polynomial 47, [99, 95, 22], ⟨247, true, (168999/500000)⟩⟩, ⟨.polynomial 74, [96, 40, 8], ⟨278, true, (175013/500000)⟩⟩, ⟨.polynomial 49, [92, 91, 22], ⟨137, true, (67269/200000)⟩⟩, ⟨.polynomial 50, [93, 19, 36], ⟨138, true, (66701/200000)⟩⟩, ⟨.polynomial 51, [94, 92, 25], ⟨139, true, (390557/1000000)⟩⟩, ⟨.polynomial 52, [20, 92, 82], ⟨389, true, (78601/200000)⟩⟩, ⟨.polynomial 53, [19, 90, 89], ⟨145, true, (62117/200000)⟩⟩]
def state46 : List Endpoint := [⟨145, true, (62117/200000)⟩, ⟨389, true, (78601/200000)⟩, ⟨139, true, (390557/1000000)⟩, ⟨138, true, (66701/200000)⟩, ⟨137, true, (67269/200000)⟩, ⟨278, true, (175013/500000)⟩, ⟨247, true, (168999/500000)⟩, ⟨245, true, (98409/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [91, 47, 26], ⟨149, true, (9899/31250)⟩⟩, ⟨.polynomial 87, [30, 48, 86], ⟨469, true, (343327/1000000)⟩⟩, ⟨.polynomial 85, [92, 90, 29], ⟨156, true, (67269/200000)⟩⟩, ⟨.polynomial 75, [44, 29, 87], ⟨189, true, (396961/1000000)⟩⟩, ⟨.polynomial 55, [18, 89, 88], ⟨689, true, (338257/1000000)⟩⟩, ⟨.polynomial 76, [113, 110, 13, 58, 80], ⟨234, true, (66463/500000)⟩⟩, ⟨.polynomial 56, [56, 9, 105, 104, 38], ⟨358, true, (159683/1000000)⟩⟩, ⟨.polynomial 57, [44, 100, 17, 106, 75], ⟨48, true, (104499/500000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (104499/500000)⟩, ⟨358, true, (159683/1000000)⟩, ⟨234, true, (66463/500000)⟩, ⟨689, true, (338257/1000000)⟩, ⟨189, true, (396961/1000000)⟩, ⟨156, true, (67269/200000)⟩, ⟨469, true, (343327/1000000)⟩, ⟨149, true, (9899/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨48, true, (104499/500000)⟩, ⟨358, true, (159683/1000000)⟩, ⟨234, true, (66463/500000)⟩, ⟨689, true, (338257/1000000)⟩, ⟨189, true, (396961/1000000)⟩, ⟨156, true, (67269/200000)⟩, ⟨469, true, (343327/1000000)⟩, ⟨149, true, (9899/31250)⟩, ⟨145, true, (62117/200000)⟩, ⟨389, true, (78601/200000)⟩, ⟨139, true, (390557/1000000)⟩, ⟨137, true, (67269/200000)⟩, ⟨278, true, (175013/500000)⟩, ⟨247, true, (168999/500000)⟩, ⟨245, true, (98409/250000)⟩, ⟨56, true, (331053/1000000)⟩, ⟨37, true, (331053/1000000)⟩, ⟨25, true, (395377/1000000)⟩, ⟨678, true, (152257/1000000)⟩, ⟨17, true, (199/2000)⟩, ⟨27, true, (209377/1000000)⟩, ⟨456, false, (10217/25000)⟩, ⟨26, true, (3991/31250)⟩, ⟨457, true, (24917/200000)⟩, ⟨456, true, (51909/250000)⟩, ⟨368, true, (24901/200000)⟩, ⟨179, true, (125439/1000000)⟩, ⟨467, true, (75999/500000)⟩, ⟨135, false, (863103/1000000)⟩, ⟨349, true, (402497/1000000)⟩, ⟨128, true, (344941/1000000)⟩, ⟨347, true, (6599/31250)⟩, ⟨47, true, (11607/100000)⟩, ⟨69, true, (195873/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 28, 29, 31, 34, 37, 39, 42, 44, 47, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [2, 65, 14, 71, 40], ⟨248, true, (160033/1000000)⟩⟩, ⟨.polynomial 6, [73, 66, 72, 9, 41], ⟨148, true, (111703/500000)⟩⟩, ⟨.polynomial 59, [73, 66, 31, 67, 42], ⟨489, true, (2353/15625)⟩⟩, ⟨.polynomial 60, [73, 68, 4, 11, 44], ⟨345, true, (137387/1000000)⟩⟩, ⟨.polynomial 61, [5, 68, 38, 69, 44], ⟨589, true, (146723/1000000)⟩⟩, ⟨.polynomial 8, [93, 12, 89, 84, 53], ⟨14, true, (7839/62500)⟩⟩, ⟨.polynomial 77, [94, 10, 90, 36, 54], ⟨18, true, (31383/250000)⟩⟩, ⟨.polynomial 88, [85, 66, 83, 13, 28], ⟨269, true, (141617/1000000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (141617/1000000)⟩, ⟨18, true, (31383/250000)⟩, ⟨14, true, (7839/62500)⟩, ⟨589, true, (146723/1000000)⟩, ⟨345, true, (137387/1000000)⟩, ⟨489, true, (2353/15625)⟩, ⟨148, true, (111703/500000)⟩, ⟨248, true, (160033/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 78, [89, 64, 20, 74, 53], ⟨279, true, (145389/1000000)⟩⟩, ⟨.polynomial 62, [86, 65, 0, 6, 56], ⟨479, true, (49317/500000)⟩⟩, ⟨.polynomial 86, [9, 43, 7, 32, 87, 93, 57], ⟨46, true, (65683/500000)⟩⟩, ⟨.polynomial 63, [76, 27, 12, 43, 82, 96, 51], ⟨78, true, (23681/125000)⟩⟩, ⟨.polynomial 17, [15, 26, 7, 90, 71, 11, 61], ⟨568, true, (218461/1000000)⟩⟩, ⟨.polynomial 64, [83, 35, 51, 95, 50, 89, 66], ⟨126, true, (62231/500000)⟩⟩, ⟨.polynomial 65, [79, 96, 15, 92, 85, 90, 54], ⟨268, true, (5253/50000)⟩⟩, ⟨.polynomial 84, [30, 25, 74, 52, 54, 84, 43], ⟨69, true, (7893/40000)⟩⟩]
def state49 : List Endpoint := [⟨69, true, (7893/40000)⟩, ⟨268, true, (5253/50000)⟩, ⟨126, true, (62231/500000)⟩, ⟨568, true, (218461/1000000)⟩, ⟨78, true, (23681/125000)⟩, ⟨46, true, (65683/500000)⟩, ⟨479, true, (49317/500000)⟩, ⟨279, true, (145389/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [15, 83, 13, 98, 93, 41, 63], ⟨346, true, (32891/250000)⟩⟩, ⟨.polynomial 79, [104, 80, 55, 48, 54, 40, 45], ⟨47, true, (58417/500000)⟩⟩, ⟨.polynomial 67, [17, 76, 15, 93, 91, 41, 67], ⟨578, true, (32907/250000)⟩⟩, ⟨.polynomial 68, [84, 30, 20, 82, 90, 81, 59], ⟨178, true, (89509/500000)⟩⟩, ⟨.polynomial 23, [90, 103, 58, 45, 57, 7, 73], ⟨168, true, (14539/125000)⟩⟩, ⟨.polynomial 69, [23, 77, 34, 30, 102, 18, 68], ⟨347, true, (213631/1000000)⟩⟩, ⟨.polynomial 24, [44, 11, 100], ⟨24, true, (176039/500000)⟩⟩, ⟨.polynomial 80, [109, 12, 6], ⟨34, true, (35593/100000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (35593/100000)⟩, ⟨24, true, (176039/500000)⟩, ⟨347, true, (213631/1000000)⟩, ⟨168, true, (14539/125000)⟩, ⟨178, true, (89509/500000)⟩, ⟨578, true, (32907/250000)⟩, ⟨47, true, (58417/500000)⟩, ⟨346, true, (32891/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 89, [106, 16, 91], ⟨239, true, (327617/1000000)⟩⟩, ⟨.polynomial 70, [11, 10, 4], ⟨128, true, (172917/500000)⟩⟩, ⟨.polynomial 81, [100, 11, 44], ⟨278, true, (350317/1000000)⟩⟩, ⟨.polynomial 71, [5, 93, 17], ⟨349, true, (81053/200000)⟩⟩, ⟨.polynomial 82, [55, 18, 85], ⟨469, true, (21477/62500)⟩⟩, ⟨.polynomial 72, [9, 55, 85], ⟨189, true, (397457/1000000)⟩⟩, ⟨.polynomial 36, [38], ⟨134, false, (137883/200000)⟩⟩, ⟨.polynomial 37, [27], ⟨135, false, (862613/1000000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (862613/1000000)⟩, ⟨134, false, (137883/200000)⟩, ⟨189, true, (397457/1000000)⟩, ⟨469, true, (21477/62500)⟩, ⟨349, true, (81053/200000)⟩, ⟨278, true, (350317/1000000)⟩, ⟨128, true, (172917/500000)⟩, ⟨239, true, (327617/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 107, 117, 52, 32, 31, 97], ⟨478, true, (117669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 18, 116, 55, 27, 112, 31], ⟨146, true, (97781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 19, 117, 56, 16, 47, 1], ⟨467, true, (19099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 70, 50, 121, 119, 45, 96], ⟨169, true, (205749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [88, 61, 119, 122, 55, 47, 16], ⟨167, true, (150631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 18, 25, 122, 121, 98, 7], ⟨179, true, (62753/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [88, 62, 114, 116, 126, 32, 76], ⟨16, true, (99541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 10, 31, 117, 119, 110, 48], ⟨368, true, (124837/1000000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (124837/1000000)⟩, ⟨16, true, (99541/1000000)⟩, ⟨179, true, (62753/500000)⟩, ⟨167, true, (150631/1000000)⟩, ⟨169, true, (205749/1000000)⟩, ⟨467, true, (19099/125000)⟩, ⟨146, true, (97781/500000)⟩, ⟨478, true, (117669/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨368, true, (124837/1000000)⟩, ⟨16, true, (99541/1000000)⟩, ⟨179, true, (62753/500000)⟩, ⟨167, true, (150631/1000000)⟩, ⟨169, true, (205749/1000000)⟩, ⟨467, true, (19099/125000)⟩, ⟨146, true, (97781/500000)⟩, ⟨135, false, (862613/1000000)⟩, ⟨134, false, (137883/200000)⟩, ⟨349, true, (81053/200000)⟩, ⟨278, true, (350317/1000000)⟩, ⟨128, true, (172917/500000)⟩, ⟨239, true, (327617/1000000)⟩, ⟨34, true, (35593/100000)⟩, ⟨24, true, (176039/500000)⟩, ⟨347, true, (213631/1000000)⟩, ⟨168, true, (14539/125000)⟩, ⟨178, true, (89509/500000)⟩, ⟨578, true, (32907/250000)⟩, ⟨47, true, (58417/500000)⟩, ⟨346, true, (32891/250000)⟩, ⟨69, true, (7893/40000)⟩, ⟨268, true, (5253/50000)⟩, ⟨479, true, (49317/500000)⟩, ⟨279, true, (145389/1000000)⟩, ⟨269, true, (141617/1000000)⟩, ⟨18, true, (31383/250000)⟩, ⟨345, true, (137387/1000000)⟩, ⟨489, true, (2353/15625)⟩, ⟨148, true, (111703/500000)⟩, ⟨248, true, (160033/1000000)⟩, ⟨689, true, (338257/1000000)⟩, ⟨156, true, (67269/200000)⟩, ⟨389, true, (78601/200000)⟩, ⟨137, true, (67269/200000)⟩, ⟨247, true, (168999/500000)⟩, ⟨245, true, (98409/250000)⟩, ⟨56, true, (331053/1000000)⟩, ⟨25, true, (395377/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 36, 37, 38, 39, 43, 45, 49, 51, 53, 54, 55, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 23, 24, 35, 85, 76, 33], ⟨378, true, (20871/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 32, 26, 23, 37, 71, 70], ⟨456, true, (209043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 63, 26, 12, 38, 72, 71], ⟨457, true, (15613/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 9, 77, 23, 97, 17, 96], ⟨26, true, (31987/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 36, 78, 44, 49, 52], ⟨456, false, (3267/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 72, 39, 46, 99, 43, 98], ⟨27, true, (210901/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 10, 78, 80, 82, 35, 34], ⟨468, true, (59169/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 68, 78, 6, 49, 33, 96], ⟨17, true, (19911/200000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (19911/200000)⟩, ⟨468, true, (59169/500000)⟩, ⟨27, true, (210901/1000000)⟩, ⟨456, false, (3267/8000)⟩, ⟨26, true, (31987/250000)⟩, ⟨457, true, (15613/125000)⟩, ⟨456, true, (209043/1000000)⟩, ⟨378, true, (20871/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 10, 31, 76, 1, 24, 39], ⟨678, true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 26, 27, 76, 46, 10, 97], ⟨67, true, (145333/1000000)⟩⟩, ⟨.polynomial 39, [4, 100, 90], ⟨25, true, (396901/1000000)⟩⟩, ⟨.polynomial 40, [102, 1, 84], ⟨37, true, (331333/1000000)⟩⟩, ⟨.polynomial 42, [31, 102, 9], ⟨45, true, (167369/500000)⟩⟩, ⟨.polynomial 43, [103, 3, 78], ⟨56, true, (331333/1000000)⟩⟩, ⟨.polynomial 46, [97, 95, 12], ⟨245, true, (395043/1000000)⟩⟩, ⟨.polynomial 47, [98, 94, 20], ⟨247, true, (42349/125000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (42349/125000)⟩, ⟨245, true, (395043/1000000)⟩, ⟨56, true, (331333/1000000)⟩, ⟨45, true, (167369/500000)⟩, ⟨37, true, (331333/1000000)⟩, ⟨25, true, (396901/1000000)⟩, ⟨67, true, (145333/1000000)⟩, ⟨678, true, (152619/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 74, [95, 38, 7], ⟨278, true, (350679/1000000)⟩⟩, ⟨.polynomial 49, [91, 90, 20], ⟨137, true, (336631/1000000)⟩⟩, ⟨.polynomial 50, [92, 18, 34], ⟨138, true, (334149/1000000)⟩⟩, ⟨.polynomial 51, [93, 91, 23], ⟨139, true, (391749/1000000)⟩⟩, ⟨.polynomial 52, [19, 91, 81], ⟨389, true, (39471/100000)⟩⟩, ⟨.polynomial 53, [18, 89, 88], ⟨145, true, (38863/125000)⟩⟩, ⟨.polynomial 54, [90, 45, 24], ⟨149, true, (15857/50000)⟩⟩, ⟨.polynomial 87, [28, 46, 85], ⟨469, true, (172213/500000)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (172213/500000)⟩, ⟨149, true, (15857/50000)⟩, ⟨145, true, (38863/125000)⟩, ⟨389, true, (39471/100000)⟩, ⟨139, true, (391749/1000000)⟩, ⟨138, true, (334149/1000000)⟩, ⟨137, true, (336631/1000000)⟩, ⟨278, true, (350679/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 85, [91, 89, 27], ⟨156, true, (336631/1000000)⟩⟩, ⟨.polynomial 75, [42, 27, 86], ⟨189, true, (99381/250000)⟩⟩, ⟨.polynomial 55, [17, 88, 87], ⟨689, true, (338619/1000000)⟩⟩, ⟨.polynomial 76, [112, 109, 39, 57, 79], ⟨234, true, (66739/500000)⟩⟩, ⟨.polynomial 56, [55, 9, 104, 103, 36], ⟨358, true, (160207/1000000)⟩⟩, ⟨.polynomial 57, [42, 99, 16, 105, 74], ⟨48, true, (52477/250000)⟩⟩, ⟨.polynomial 58, [2, 100, 15, 106, 75], ⟨248, true, (40157/250000)⟩⟩, ⟨.polynomial 6, [108, 101, 107, 9, 76], ⟨148, true, (223503/1000000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (223503/1000000)⟩, ⟨248, true, (40157/250000)⟩, ⟨48, true, (52477/250000)⟩, ⟨358, true, (160207/1000000)⟩, ⟨234, true, (66739/500000)⟩, ⟨689, true, (338619/1000000)⟩, ⟨189, true, (99381/250000)⟩, ⟨156, true, (336631/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨148, true, (223503/1000000)⟩, ⟨248, true, (40157/250000)⟩, ⟨48, true, (52477/250000)⟩, ⟨358, true, (160207/1000000)⟩, ⟨234, true, (66739/500000)⟩, ⟨689, true, (338619/1000000)⟩, ⟨189, true, (99381/250000)⟩, ⟨156, true, (336631/1000000)⟩, ⟨469, true, (172213/500000)⟩, ⟨149, true, (15857/50000)⟩, ⟨145, true, (38863/125000)⟩, ⟨389, true, (39471/100000)⟩, ⟨139, true, (391749/1000000)⟩, ⟨137, true, (336631/1000000)⟩, ⟨278, true, (350679/1000000)⟩, ⟨247, true, (42349/125000)⟩, ⟨245, true, (395043/1000000)⟩, ⟨56, true, (331333/1000000)⟩, ⟨37, true, (331333/1000000)⟩, ⟨25, true, (396901/1000000)⟩, ⟨678, true, (152619/1000000)⟩, ⟨17, true, (19911/200000)⟩, ⟨27, true, (210901/1000000)⟩, ⟨456, false, (3267/8000)⟩, ⟨26, true, (31987/250000)⟩, ⟨457, true, (15613/125000)⟩, ⟨456, true, (209043/1000000)⟩, ⟨368, true, (124837/1000000)⟩, ⟨179, true, (62753/500000)⟩, ⟨467, true, (19099/125000)⟩, ⟨135, false, (862613/1000000)⟩, ⟨349, true, (81053/200000)⟩, ⟨128, true, (172917/500000)⟩, ⟨347, true, (213631/1000000)⟩, ⟨47, true, (58417/500000)⟩, ⟨69, true, (7893/40000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116713/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 30, 32, 34, 37, 39, 41, 43, 47, 51, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 59, [73, 66, 31, 67, 42], ⟨489, true, (151433/1000000)⟩⟩, ⟨.polynomial 60, [73, 68, 4, 11, 44], ⟨345, true, (34411/250000)⟩⟩, ⟨.polynomial 61, [5, 68, 38, 69, 44], ⟨589, true, (73441/500000)⟩⟩, ⟨.polynomial 8, [93, 12, 89, 84, 53], ⟨14, true, (125487/1000000)⟩⟩, ⟨.polynomial 77, [94, 10, 90, 36, 54], ⟨18, true, (125779/1000000)⟩⟩, ⟨.polynomial 88, [85, 66, 83, 13, 28], ⟨269, true, (141973/1000000)⟩⟩, ⟨.polynomial 78, [89, 64, 20, 74, 53], ⟨279, true, (7277/50000)⟩⟩, ⟨.polynomial 62, [86, 65, 0, 6, 56], ⟨479, true, (98799/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (98799/1000000)⟩, ⟨279, true, (7277/50000)⟩, ⟨269, true, (141973/1000000)⟩, ⟨18, true, (125779/1000000)⟩, ⟨14, true, (125487/1000000)⟩, ⟨589, true, (73441/500000)⟩, ⟨345, true, (34411/250000)⟩, ⟨489, true, (151433/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 86, [9, 43, 7, 32, 87, 93, 57], ⟨46, true, (16491/125000)⟩⟩, ⟨.polynomial 63, [76, 27, 12, 43, 82, 96, 51], ⟨78, true, (47533/250000)⟩⟩, ⟨.polynomial 17, [15, 26, 7, 90, 71, 11, 61], ⟨568, true, (219373/1000000)⟩⟩, ⟨.polynomial 65, [78, 95, 14, 91, 84, 89, 53], ⟨268, true, (105219/1000000)⟩⟩, ⟨.polynomial 84, [29, 24, 73, 51, 53, 83, 42], ⟨69, true, (99011/500000)⟩⟩, ⟨.polynomial 66, [14, 82, 12, 97, 92, 40, 62], ⟨346, true, (6599/50000)⟩⟩, ⟨.polynomial 79, [103, 79, 54, 47, 53, 39, 44], ⟨47, true, (117249/1000000)⟩⟩, ⟨.polynomial 67, [16, 75, 14, 92, 90, 40, 66], ⟨578, true, (132033/1000000)⟩⟩]
def state58 : List Endpoint := [⟨578, true, (132033/1000000)⟩, ⟨47, true, (117249/1000000)⟩, ⟨346, true, (6599/50000)⟩, ⟨69, true, (99011/500000)⟩, ⟨268, true, (105219/1000000)⟩, ⟨568, true, (219373/1000000)⟩, ⟨78, true, (47533/250000)⟩, ⟨46, true, (16491/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 68, [83, 29, 19, 81, 89, 80, 58], ⟨178, true, (2801/15625)⟩⟩, ⟨.polynomial 23, [89, 102, 57, 44, 56, 6, 72], ⟨168, true, (23293/200000)⟩⟩, ⟨.polynomial 69, [22, 76, 33, 29, 101, 17, 67], ⟨347, true, (214973/1000000)⟩⟩, ⟨.polynomial 24, [43, 10, 99], ⟨24, true, (88219/250000)⟩⟩, ⟨.polynomial 80, [108, 11, 6], ⟨34, true, (89227/250000)⟩⟩, ⟨.polynomial 89, [105, 15, 90], ⟨239, true, (327973/1000000)⟩⟩, ⟨.polynomial 81, [98, 10, 42], ⟨278, true, (175419/500000)⟩⟩, ⟨.polynomial 71, [4, 91, 15], ⟨349, true, (101693/250000)⟩⟩]
def state59 : List Endpoint := [⟨349, true, (101693/250000)⟩, ⟨278, true, (175419/500000)⟩, ⟨239, true, (327973/1000000)⟩, ⟨34, true, (89227/250000)⟩, ⟨24, true, (88219/250000)⟩, ⟨347, true, (214973/1000000)⟩, ⟨168, true, (23293/200000)⟩, ⟨178, true, (2801/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [53, 16, 83], ⟨469, true, (344591/1000000)⟩⟩, ⟨.polynomial 72, [8, 53, 83], ⟨189, true, (39777/100000)⟩⟩, ⟨.polynomial 36, [36], ⟨134, false, (86137/125000)⟩⟩, ⟨.polynomial 37, [25], ⟨135, false, (215589/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 105, 115, 50, 30, 29, 95], ⟨478, true, (7367/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 17, 114, 53, 25, 110, 29], ⟨146, true, (195663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 18, 115, 54, 15, 45, 1], ⟨467, true, (76611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 68, 48, 119, 117, 43, 94], ⟨169, true, (25787/125000)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (25787/125000)⟩, ⟨467, true, (76611/500000)⟩, ⟨146, true, (195663/1000000)⟩, ⟨478, true, (7367/62500)⟩, ⟨135, false, (215589/250000)⟩, ⟨134, false, (86137/125000)⟩, ⟨189, true, (39777/100000)⟩, ⟨469, true, (344591/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 59, 117, 120, 53, 45, 15], ⟨167, true, (30151/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 17, 23, 120, 119, 96, 7], ⟨179, true, (125539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [86, 60, 112, 114, 124, 30, 74], ⟨16, true, (99549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 10, 29, 115, 117, 108, 46], ⟨368, true, (62509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 28, 29, 51, 118, 109, 47], ⟨378, true, (209641/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 42, 31, 25, 53, 104, 103], ⟨456, true, (20971/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [87, 96, 31, 15, 54, 105, 104], ⟨457, true, (62527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 110, 25, 130, 19, 129], ⟨26, true, (16009/125000)⟩⟩]
def state61 : List Endpoint := [⟨26, true, (16009/125000)⟩, ⟨457, true, (62527/500000)⟩, ⟨456, true, (20971/100000)⟩, ⟨378, true, (209641/1000000)⟩, ⟨368, true, (62509/500000)⟩, ⟨16, true, (99549/1000000)⟩, ⟨179, true, (125539/1000000)⟩, ⟨167, true, (30151/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨26, true, (16009/125000)⟩, ⟨457, true, (62527/500000)⟩, ⟨456, true, (20971/100000)⟩, ⟨378, true, (209641/1000000)⟩, ⟨368, true, (62509/500000)⟩, ⟨16, true, (99549/1000000)⟩, ⟨179, true, (125539/1000000)⟩, ⟨167, true, (30151/200000)⟩, ⟨169, true, (25787/125000)⟩, ⟨467, true, (76611/500000)⟩, ⟨135, false, (215589/250000)⟩, ⟨134, false, (86137/125000)⟩, ⟨349, true, (101693/250000)⟩, ⟨239, true, (327973/1000000)⟩, ⟨34, true, (89227/250000)⟩, ⟨347, true, (214973/1000000)⟩, ⟨168, true, (23293/200000)⟩, ⟨178, true, (2801/15625)⟩, ⟨578, true, (132033/1000000)⟩, ⟨47, true, (117249/1000000)⟩, ⟨69, true, (99011/500000)⟩, ⟨268, true, (105219/1000000)⟩, ⟨479, true, (98799/1000000)⟩, ⟨18, true, (125779/1000000)⟩, ⟨345, true, (34411/250000)⟩, ⟨489, true, (151433/1000000)⟩, ⟨148, true, (223503/1000000)⟩, ⟨248, true, (40157/250000)⟩, ⟨689, true, (338619/1000000)⟩, ⟨156, true, (336631/1000000)⟩, ⟨137, true, (336631/1000000)⟩, ⟨56, true, (331333/1000000)⟩, ⟨25, true, (396901/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨389, false, (37172450723/55000000000)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨129, false, (54963179613/100000000000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 18, 19, 21, 22, 23, 24, 25, 27, 28, 32, 35, 38, 39, 40, 41, 45, 47, 53, 57, 59, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 29, 67, 34, 38, 41], ⟨456, false, (102059/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 61, 31, 36, 88, 33, 87], ⟨27, true, (211631/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [46, 10, 67, 69, 71, 28, 27], ⟨468, true, (23693/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [45, 57, 67, 6, 39, 26, 85], ⟨17, true, (99589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 10, 26, 65, 1, 20, 32], ⟨678, true, (191/1250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 22, 23, 65, 36, 10, 86], ⟨67, true, (36367/250000)⟩⟩, ⟨.polynomial 39, [4, 89, 79], ⟨25, true, (397631/1000000)⟩⟩, ⟨.polynomial 40, [91, 1, 73], ⟨37, true, (82867/250000)⟩⟩]
def state62 : List Endpoint := [⟨37, true, (82867/250000)⟩, ⟨25, true, (397631/1000000)⟩, ⟨67, true, (36367/250000)⟩, ⟨678, true, (191/1250)⟩, ⟨17, true, (99589/1000000)⟩, ⟨468, true, (23693/200000)⟩, ⟨27, true, (211631/1000000)⟩, ⟨456, false, (102059/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 42, [27, 91, 9], ⟨45, true, (335303/1000000)⟩⟩, ⟨.polynomial 43, [92, 3, 67], ⟨56, true, (82867/250000)⟩⟩, ⟨.polynomial 46, [86, 84, 12], ⟨245, true, (39571/100000)⟩⟩, ⟨.polynomial 47, [87, 83, 20], ⟨247, true, (169611/500000)⟩⟩, ⟨.polynomial 74, [84, 33, 7], ⟨278, true, (351019/1000000)⟩⟩, ⟨.polynomial 49, [80, 79, 20], ⟨137, true, (67351/200000)⟩⟩, ⟨.polynomial 50, [81, 18, 30], ⟨138, true, (334483/1000000)⟩⟩, ⟨.polynomial 51, [82, 80, 23], ⟨139, true, (49037/125000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (49037/125000)⟩, ⟨138, true, (334483/1000000)⟩, ⟨137, true, (67351/200000)⟩, ⟨278, true, (351019/1000000)⟩, ⟨247, true, (169611/500000)⟩, ⟨245, true, (39571/100000)⟩, ⟨56, true, (82867/250000)⟩, ⟨45, true, (335303/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 52, [19, 80, 70], ⟨389, true, (395641/1000000)⟩⟩, ⟨.polynomial 53, [18, 78, 77], ⟨145, true, (155527/500000)⟩⟩, ⟨.polynomial 54, [79, 40, 24], ⟨149, true, (158669/500000)⟩⟩, ⟨.polynomial 87, [28, 41, 74], ⟨469, true, (345021/1000000)⟩⟩, ⟨.polynomial 85, [80, 78, 27], ⟨156, true, (67351/200000)⟩⟩, ⟨.polynomial 55, [16, 76, 75], ⟨689, true, (847/2500)⟩⟩, ⟨.polynomial 76, [100, 97, 35, 49, 67], ⟨234, true, (66883/500000)⟩⟩, ⟨.polynomial 56, [47, 8, 92, 91, 34], ⟨358, true, (160473/1000000)⟩⟩]
def state64 : List Endpoint := [⟨358, true, (160473/1000000)⟩, ⟨234, true, (66883/500000)⟩, ⟨689, true, (847/2500)⟩, ⟨156, true, (67351/200000)⟩, ⟨469, true, (345021/1000000)⟩, ⟨149, true, (158669/500000)⟩, ⟨145, true, (155527/500000)⟩, ⟨389, true, (395641/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 57, [38, 87, 15, 93, 62], ⟨48, true, (210377/1000000)⟩⟩, ⟨.polynomial 58, [2, 88, 14, 94, 63], ⟨248, true, (160919/1000000)⟩⟩, ⟨.polynomial 6, [96, 89, 95, 8, 64], ⟨148, true, (223549/1000000)⟩⟩, ⟨.polynomial 59, [96, 89, 39, 90, 65], ⟨489, true, (151891/1000000)⟩⟩, ⟨.polynomial 60, [96, 91, 4, 10, 67], ⟨345, true, (137773/1000000)⟩⟩, ⟨.polynomial 61, [5, 91, 62, 92, 67], ⟨589, true, (146963/1000000)⟩⟩, ⟨.polynomial 8, [116, 11, 112, 107, 76], ⟨14, true, (125521/1000000)⟩⟩, ⟨.polynomial 88, [107, 88, 105, 11, 30], ⟨269, true, (142157/1000000)⟩⟩]
def state65 : List Endpoint := [⟨269, true, (142157/1000000)⟩, ⟨14, true, (125521/1000000)⟩, ⟨589, true, (146963/1000000)⟩, ⟨345, true, (137773/1000000)⟩, ⟨489, true, (151891/1000000)⟩, ⟨148, true, (223549/1000000)⟩, ⟨248, true, (160919/1000000)⟩, ⟨48, true, (210377/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨269, true, (142157/1000000)⟩, ⟨14, true, (125521/1000000)⟩, ⟨589, true, (146963/1000000)⟩, ⟨345, true, (137773/1000000)⟩, ⟨489, true, (151891/1000000)⟩, ⟨148, true, (223549/1000000)⟩, ⟨248, true, (160919/1000000)⟩, ⟨48, true, (210377/1000000)⟩, ⟨358, true, (160473/1000000)⟩, ⟨234, true, (66883/500000)⟩, ⟨689, true, (847/2500)⟩, ⟨156, true, (67351/200000)⟩, ⟨145, true, (155527/500000)⟩, ⟨389, true, (395641/1000000)⟩, ⟨139, true, (49037/125000)⟩, ⟨137, true, (67351/200000)⟩, ⟨278, true, (351019/1000000)⟩, ⟨247, true, (169611/500000)⟩, ⟨245, true, (39571/100000)⟩, ⟨56, true, (82867/250000)⟩, ⟨37, true, (82867/250000)⟩, ⟨25, true, (397631/1000000)⟩, ⟨678, true, (191/1250)⟩, ⟨17, true, (99589/1000000)⟩, ⟨27, true, (211631/1000000)⟩, ⟨26, true, (16009/125000)⟩, ⟨457, true, (62527/500000)⟩, ⟨456, true, (20971/100000)⟩, ⟨368, true, (62509/500000)⟩, ⟨179, true, (125539/1000000)⟩, ⟨467, true, (76611/500000)⟩, ⟨135, false, (215589/250000)⟩, ⟨347, true, (214973/1000000)⟩, ⟨47, true, (117249/1000000)⟩, ⟨69, true, (99011/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨249, false, (219083/250000)⟩, ⟨245, false, (42239123991/62500000000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨38, false, (632950502237/1100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26531/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 34, 36, 38, 41, 42, 47, 51, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 78, [79, 54, 16, 64, 44], ⟨279, true, (72809/500000)⟩⟩, ⟨.polynomial 62, [76, 55, 0, 5, 47], ⟨479, true, (98889/1000000)⟩⟩, ⟨.polynomial 86, [8, 36, 6, 27, 77, 83, 48], ⟨46, true, (13221/100000)⟩⟩, ⟨.polynomial 63, [66, 23, 11, 36, 72, 86, 43], ⟨78, true, (47623/250000)⟩⟩, ⟨.polynomial 17, [14, 22, 6, 80, 61, 10, 51], ⟨568, true, (109907/500000)⟩⟩, ⟨.polynomial 65, [68, 85, 13, 81, 74, 79, 45], ⟨268, true, (1053/10000)⟩⟩, ⟨.polynomial 66, [12, 71, 10, 86, 81, 34, 52], ⟨346, true, (132203/1000000)⟩⟩, ⟨.polynomial 79, [92, 68, 46, 39, 45, 33, 38], ⟨47, true, (117471/1000000)⟩⟩]
def state66 : List Endpoint := [⟨47, true, (117471/1000000)⟩, ⟨346, true, (132203/1000000)⟩, ⟨268, true, (1053/10000)⟩, ⟨568, true, (109907/500000)⟩, ⟨78, true, (47623/250000)⟩, ⟨46, true, (13221/100000)⟩, ⟨479, true, (98889/1000000)⟩, ⟨279, true, (72809/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 67, [14, 64, 12, 81, 79, 34, 55], ⟨578, true, (132231/1000000)⟩⟩, ⟨.polynomial 68, [72, 24, 17, 70, 78, 69, 49], ⟨178, true, (179383/1000000)⟩⟩, ⟨.polynomial 23, [78, 91, 49, 38, 48, 5, 61], ⟨168, true, (58271/500000)⟩⟩, ⟨.polynomial 69, [20, 65, 28, 24, 90, 15, 57], ⟨347, true, (215703/1000000)⟩⟩, ⟨.polynomial 24, [37, 9, 88], ⟨24, true, (176641/500000)⟩⟩, ⟨.polynomial 80, [97, 10, 6], ⟨34, true, (357413/1000000)⟩⟩, ⟨.polynomial 89, [94, 14, 79], ⟨239, true, (328157/1000000)⟩⟩, ⟨.polynomial 81, [87, 9, 37], ⟨278, true, (3511/10000)⟩⟩]
def state67 : List Endpoint := [⟨278, true, (3511/10000)⟩, ⟨239, true, (328157/1000000)⟩, ⟨34, true, (357413/1000000)⟩, ⟨24, true, (176641/500000)⟩, ⟨347, true, (215703/1000000)⟩, ⟨168, true, (58271/500000)⟩, ⟨178, true, (179383/1000000)⟩, ⟨578, true, (132231/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [4, 80, 14], ⟨349, true, (50949/125000)⟩⟩, ⟨.polynomial 82, [47, 15, 72], ⟨469, true, (345111/1000000)⟩⟩, ⟨.polynomial 72, [8, 47, 72], ⟨189, true, (198961/500000)⟩⟩, ⟨.polynomial 36, [31], ⟨134, false, (344473/500000)⟩⟩, ⟨.polynomial 37, [23], ⟨135, false, (862227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 94, 104, 45, 28, 27, 84], ⟨478, true, (58987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 16, 103, 47, 23, 99, 27], ⟨146, true, (39143/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 17, 104, 48, 15, 40, 1], ⟨467, true, (153451/1000000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (153451/1000000)⟩, ⟨146, true, (39143/200000)⟩, ⟨478, true, (58987/500000)⟩, ⟨135, false, (862227/1000000)⟩, ⟨134, false, (344473/500000)⟩, ⟨189, true, (198961/500000)⟩, ⟨469, true, (345111/1000000)⟩, ⟨349, true, (50949/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 60, 43, 108, 106, 38, 83], ⟨169, true, (4131/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 53, 106, 109, 48, 40, 15], ⟨167, true, (150817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 17, 22, 109, 108, 85, 7], ⟨179, true, (31389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 54, 101, 103, 113, 28, 66], ⟨16, true, (49777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 10, 28, 104, 106, 97, 41], ⟨368, true, (125117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 27, 28, 46, 107, 98, 42], ⟨378, true, (4203/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 40, 30, 24, 48, 93, 92], ⟨456, true, (210031/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [77, 85, 30, 15, 49, 94, 93], ⟨457, true, (31281/250000)⟩⟩]
def state69 : List Endpoint := [⟨457, true, (31281/250000)⟩, ⟨456, true, (210031/1000000)⟩, ⟨378, true, (4203/20000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨16, true, (49777/500000)⟩, ⟨179, true, (31389/250000)⟩, ⟨167, true, (150817/1000000)⟩, ⟨169, true, (4131/20000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨457, true, (31281/250000)⟩, ⟨456, true, (210031/1000000)⟩, ⟨378, true, (4203/20000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨16, true, (49777/500000)⟩, ⟨179, true, (31389/250000)⟩, ⟨167, true, (150817/1000000)⟩, ⟨169, true, (4131/20000)⟩, ⟨467, true, (153451/1000000)⟩, ⟨146, true, (39143/200000)⟩, ⟨135, false, (862227/1000000)⟩, ⟨134, false, (344473/500000)⟩, ⟨349, true, (50949/125000)⟩, ⟨239, true, (328157/1000000)⟩, ⟨34, true, (357413/1000000)⟩, ⟨24, true, (176641/500000)⟩, ⟨347, true, (215703/1000000)⟩, ⟨168, true, (58271/500000)⟩, ⟨178, true, (179383/1000000)⟩, ⟨578, true, (132231/1000000)⟩, ⟨47, true, (117471/1000000)⟩, ⟨346, true, (132203/1000000)⟩, ⟨268, true, (1053/10000)⟩, ⟨479, true, (98889/1000000)⟩, ⟨345, true, (137773/1000000)⟩, ⟨489, true, (151891/1000000)⟩, ⟨148, true, (223549/1000000)⟩, ⟨248, true, (160919/1000000)⟩, ⟨689, true, (847/2500)⟩, ⟨156, true, (67351/200000)⟩, ⟨137, true, (67351/200000)⟩, ⟨56, true, (82867/250000)⟩, ⟨25, true, (397631/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨249, false, (219083/250000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 35, 36, 37, 38, 42, 43, 47, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 9, 63, 21, 82, 15, 81], ⟨26, true, (25627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 30, 64, 35, 39, 42], ⟨456, false, (102043/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 58, 32, 37, 84, 34, 83], ⟨27, true, (211977/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [46, 10, 64, 66, 68, 29, 28], ⟨468, true, (118533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 9, 27, 61, 0, 21, 32], ⟨678, true, (38223/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 23, 24, 61, 36, 9, 81], ⟨67, true, (72767/500000)⟩⟩, ⟨.polynomial 40, [85, 0, 68], ⟨37, true, (165767/500000)⟩⟩, ⟨.polynomial 42, [27, 85, 7], ⟨45, true, (67119/200000)⟩⟩]
def state70 : List Endpoint := [⟨45, true, (67119/200000)⟩, ⟨37, true, (165767/500000)⟩, ⟨67, true, (72767/500000)⟩, ⟨678, true, (38223/250000)⟩, ⟨468, true, (118533/1000000)⟩, ⟨27, true, (211977/1000000)⟩, ⟨456, false, (102043/250000)⟩, ⟨26, true, (25627/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 43, [86, 2, 62], ⟨56, true, (165767/500000)⟩⟩, ⟨.polynomial 46, [81, 79, 10], ⟨245, true, (396031/1000000)⟩⟩, ⟨.polynomial 47, [82, 78, 18], ⟨247, true, (339451/1000000)⟩⟩, ⟨.polynomial 74, [79, 33, 6], ⟨278, true, (43899/125000)⟩⟩, ⟨.polynomial 49, [75, 74, 18], ⟨137, true, (336817/1000000)⟩⟩, ⟨.polynomial 50, [76, 16, 30], ⟨138, true, (334659/1000000)⟩⟩, ⟨.polynomial 51, [77, 75, 21], ⟨139, true, (7851/20000)⟩⟩, ⟨.polynomial 52, [17, 75, 65], ⟨389, true, (7923/20000)⟩⟩]
def state71 : List Endpoint := [⟨389, true, (7923/20000)⟩, ⟨139, true, (7851/20000)⟩, ⟨138, true, (334659/1000000)⟩, ⟨137, true, (336817/1000000)⟩, ⟨278, true, (43899/125000)⟩, ⟨247, true, (339451/1000000)⟩, ⟨245, true, (396031/1000000)⟩, ⟨56, true, (165767/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 53, [16, 73, 72], ⟨145, true, (77781/250000)⟩⟩, ⟨.polynomial 87, [25, 40, 68], ⟨469, true, (17267/50000)⟩⟩, ⟨.polynomial 85, [74, 72, 24], ⟨156, true, (336817/1000000)⟩⟩, ⟨.polynomial 55, [14, 70, 69], ⟨689, true, (84723/250000)⟩⟩, ⟨.polynomial 76, [93, 91, 33, 47, 64], ⟨234, true, (33477/250000)⟩⟩, ⟨.polynomial 56, [45, 7, 86, 85, 32], ⟨358, true, (80303/500000)⟩⟩, ⟨.polynomial 57, [36, 81, 14, 87, 60], ⟨48, true, (10531/50000)⟩⟩, ⟨.polynomial 58, [2, 82, 13, 88, 61], ⟨248, true, (161059/1000000)⟩⟩]
def state72 : List Endpoint := [⟨248, true, (161059/1000000)⟩, ⟨48, true, (10531/50000)⟩, ⟨358, true, (80303/500000)⟩, ⟨234, true, (33477/250000)⟩, ⟨689, true, (84723/250000)⟩, ⟨156, true, (336817/1000000)⟩, ⟨469, true, (17267/50000)⟩, ⟨145, true, (77781/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨248, true, (161059/1000000)⟩, ⟨48, true, (10531/50000)⟩, ⟨358, true, (80303/500000)⟩, ⟨234, true, (33477/250000)⟩, ⟨689, true, (84723/250000)⟩, ⟨156, true, (336817/1000000)⟩, ⟨469, true, (17267/50000)⟩, ⟨145, true, (77781/250000)⟩, ⟨389, true, (7923/20000)⟩, ⟨139, true, (7851/20000)⟩, ⟨137, true, (336817/1000000)⟩, ⟨278, true, (43899/125000)⟩, ⟨247, true, (339451/1000000)⟩, ⟨245, true, (396031/1000000)⟩, ⟨56, true, (165767/500000)⟩, ⟨37, true, (165767/500000)⟩, ⟨678, true, (38223/250000)⟩, ⟨27, true, (211977/1000000)⟩, ⟨456, false, (102043/250000)⟩, ⟨26, true, (25627/200000)⟩, ⟨457, true, (31281/250000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨179, true, (31389/250000)⟩, ⟨467, true, (153451/1000000)⟩, ⟨135, false, (862227/1000000)⟩, ⟨349, true, (50949/125000)⟩, ⟨347, true, (215703/1000000)⟩, ⟨47, true, (117471/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (166153884027/200000000000)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨249, false, (219083/250000)⟩, ⟨58, false, (87104026169/100000000000)⟩, ⟨35, false, (174737/200000)⟩, ⟨28, false, (632459066721/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (26531/62500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 27, 29, 32, 34, 36, 40, 44, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 6, [58, 52, 57, 7, 32], ⟨148, true, (22357/100000)⟩⟩, ⟨.polynomial 59, [58, 52, 26, 53, 33], ⟨489, true, (7607/50000)⟩⟩, ⟨.polynomial 60, [58, 54, 4, 9, 35], ⟨345, true, (34459/250000)⟩⟩, ⟨.polynomial 61, [5, 54, 31, 55, 35], ⟨589, true, (36751/250000)⟩⟩, ⟨.polynomial 88, [68, 51, 66, 10, 22], ⟨269, true, (35563/250000)⟩⟩, ⟨.polynomial 78, [71, 49, 16, 58, 41], ⟨279, true, (72829/500000)⟩⟩, ⟨.polynomial 62, [69, 50, 0, 4, 44], ⟨479, true, (98937/1000000)⟩⟩, ⟨.polynomial 63, [59, 22, 9, 34, 64, 77, 39], ⟨78, true, (4767/25000)⟩⟩]
def state73 : List Endpoint := [⟨78, true, (4767/25000)⟩, ⟨479, true, (98937/1000000)⟩, ⟨279, true, (72829/500000)⟩, ⟨269, true, (35563/250000)⟩, ⟨589, true, (36751/250000)⟩, ⟨345, true, (34459/250000)⟩, ⟨489, true, (7607/50000)⟩, ⟨148, true, (22357/100000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 17, [12, 21, 4, 72, 55, 8, 47], ⟨568, true, (220029/1000000)⟩⟩, ⟨.polynomial 65, [61, 76, 11, 73, 66, 71, 41], ⟨268, true, (105341/1000000)⟩⟩, ⟨.polynomial 79, [82, 60, 41, 36, 40, 30, 34], ⟨47, true, (117589/1000000)⟩⟩, ⟨.polynomial 67, [11, 57, 9, 72, 70, 31, 50], ⟨578, true, (16541/125000)⟩⟩, ⟨.polynomial 68, [64, 22, 14, 62, 69, 61, 44], ⟨178, true, (89721/500000)⟩⟩, ⟨.polynomial 23, [69, 81, 44, 34, 43, 4, 54], ⟨168, true, (116581/1000000)⟩⟩, ⟨.polynomial 69, [17, 58, 26, 22, 80, 12, 52], ⟨347, true, (108049/500000)⟩⟩, ⟨.polynomial 81, [75, 5, 31], ⟨278, true, (351233/1000000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (351233/1000000)⟩, ⟨347, true, (108049/500000)⟩, ⟨168, true, (116581/1000000)⟩, ⟨178, true, (89721/500000)⟩, ⟨578, true, (16541/125000)⟩, ⟨47, true, (117589/1000000)⟩, ⟨268, true, (105341/1000000)⟩, ⟨568, true, (220029/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 71, [1, 69, 9], ⟨349, true, (81607/200000)⟩⟩, ⟨.polynomial 82, [40, 10, 62], ⟨469, true, (86347/250000)⟩⟩, ⟨.polynomial 72, [5, 40, 62], ⟨189, true, (198999/500000)⟩⟩, ⟨.polynomial 37, [16], ⟨135, false, (215541/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 81, 90, 37, 21, 20, 72], ⟨478, true, (59013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 11, 89, 40, 10, 33, 0], ⟨467, true, (38393/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 51, 36, 93, 91, 31, 70], ⟨169, true, (206669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 11, 15, 93, 92, 71, 4], ⟨179, true, (31391/250000)⟩⟩]
def state75 : List Endpoint := [⟨179, true, (31391/250000)⟩, ⟨169, true, (206669/1000000)⟩, ⟨467, true, (38393/250000)⟩, ⟨478, true, (59013/500000)⟩, ⟨135, false, (215541/250000)⟩, ⟨189, true, (198999/500000)⟩, ⟨469, true, (86347/250000)⟩, ⟨349, true, (81607/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨179, true, (31391/250000)⟩, ⟨169, true, (206669/1000000)⟩, ⟨467, true, (38393/250000)⟩, ⟨135, false, (215541/250000)⟩, ⟨469, true, (86347/250000)⟩, ⟨349, true, (81607/200000)⟩, ⟨278, true, (351233/1000000)⟩, ⟨168, true, (116581/1000000)⟩, ⟨268, true, (105341/1000000)⟩, ⟨479, true, (98937/1000000)⟩, ⟨279, true, (72829/500000)⟩, ⟨269, true, (35563/250000)⟩, ⟨489, true, (7607/50000)⟩, ⟨148, true, (22357/100000)⟩, ⟨689, true, (84723/250000)⟩, ⟨156, true, (336817/1000000)⟩, ⟨389, true, (7923/20000)⟩, ⟨245, true, (396031/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (35969/62500)⟩, ⟨145, false, (35969/62500)⟩, ⟨378, false, (4425999718991/11000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (219083/250000)⟩, ⟨249, false, (219083/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 6, 7, 8, 10, 14, 17, 18, 19, 22, 23, 28, 29, 32, 37, 53, 56, 58, 59, 60, 61, 62, 63, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [25, 4, 11, 43, 44, 37, 16], ⟨368, true, (125171/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [25, 27, 11, 7, 18, 34, 33], ⟨457, true, (62579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [5, 17, 38, 20, 21, 23], ⟨456, false, (20407/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [26, 4, 38, 39, 40, 16, 15], ⟨468, true, (118569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [24, 4, 13, 35, 0, 11, 18], ⟨678, true, (152939/1000000)⟩⟩, ⟨.polynomial 41, [54, 52, 4], ⟨38, true, (311171/1000000)⟩⟩, ⟨.polynomial 47, [49, 45, 8], ⟨247, true, (84893/250000)⟩⟩, ⟨.polynomial 74, [46, 15, 2], ⟨278, true, (4391/12500)⟩⟩]
def state76 : List Endpoint := [⟨278, true, (4391/12500)⟩, ⟨247, true, (84893/250000)⟩, ⟨38, true, (311171/1000000)⟩, ⟨678, true, (152939/1000000)⟩, ⟨468, true, (118569/1000000)⟩, ⟨456, false, (20407/50000)⟩, ⟨457, true, (62579/500000)⟩, ⟨368, true, (125171/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 53, [6, 39, 38], ⟨145, true, (155579/500000)⟩⟩, ⟨.polynomial 87, [11, 18, 36], ⟨469, true, (345509/1000000)⟩⟩, ⟨.polynomial 59, [47, 42, 15, 43, 29], ⟨489, true, (6091/40000)⟩⟩, ⟨.polynomial 88, [54, 40, 52, 1, 8], ⟨269, true, (71151/500000)⟩⟩, ⟨.polynomial 78, [57, 38, 4, 46, 34], ⟨279, true, (145679/1000000)⟩⟩, ⟨.polynomial 62, [55, 39, 0, 2, 37], ⟨479, true, (98963/1000000)⟩⟩, ⟨.polynomial 89, [60, 2, 49], ⟨239, true, (164151/500000)⟩⟩, ⟨.polynomial 29, [55, 2, 43], ⟨259, true, (331679/1000000)⟩⟩]
def state77 : List Endpoint := [⟨259, true, (331679/1000000)⟩, ⟨239, true, (164151/500000)⟩, ⟨479, true, (98963/1000000)⟩, ⟨279, true, (145679/1000000)⟩, ⟨269, true, (71151/500000)⟩, ⟨489, true, (6091/40000)⟩, ⟨469, true, (345509/1000000)⟩, ⟨145, true, (155579/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨259, true, (331679/1000000)⟩, ⟨239, true, (164151/500000)⟩, ⟨479, true, (98963/1000000)⟩, ⟨145, true, (155579/500000)⟩, ⟨247, true, (84893/250000)⟩, ⟨38, true, (311171/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 7, 9, 10, 34, 53, 54, 55, 56, 61, 62, 63, 64, 66, 67] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 36, [3], ⟨134, false, (344421/500000)⟩⟩]
def state78 : List Endpoint := [⟨134, false, (344421/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-311171/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-164151/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-331679/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((344421/500000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-27417/200000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-98963/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-84893/250000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (311171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((311171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (164151/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((164151/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (331679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((331679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (344421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((344421/500000):ℚ):ℝ) at he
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
  · have he := hb (⟨356, true, (27417/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((27417/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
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
  · have he := hb (⟨479, true, (98963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((98963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (84893/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((84893/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((62041/500000),(573939/1000000)), ((123691/1000000),(54183/100000)), ((149369/250000),(436557/500000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((424507/1000000),(175181/200000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]

def box0 : Box := [((24799/200000),(287109/500000)), ((30917/250000),(545383/1000000)), ((596007/1000000),(174717/200000)), ((26531/62500),(34721/40000)), ((596007/1000000),(174737/200000)), ((26531/62500),(175201/200000)), ((286269/1000000),(736673/1000000)), ((124013/1000000),(241121/500000)), ((198269/400000),(146533/200000)), ((567351/1000000),(853017/1000000)), ((204417/250000),1), ((132869/1000000),(31657/55000)), ((30917/250000),(271003/500000)), ((791937/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(132869/1000000)⟩, ⟨1,1,false,(545383/1000000)⟩, ⟨2,10,true,(204417/250000)⟩, ⟨2,13,true,(791937/1000000)⟩, ⟨3,12,false,(271003/500000)⟩, ⟨4,2,false,(174717/200000)⟩, ⟨5,3,false,(34721/40000)⟩, ⟨6,7,true,(124013/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24799/200000),(287109/500000)), ((30917/250000),(545383/1000000)), ((298393/500000),(174717/200000)), ((26531/62500),(34721/40000)), ((298393/500000),(174737/200000)), ((26531/62500),(175201/200000)), ((11471/40000),(736549/1000000)), ((124013/1000000),(482223/1000000)), ((198269/400000),(728861/1000000)), ((567691/1000000),(842143/1000000)), ((204417/250000),1), ((132869/1000000),(31657/55000)), ((30917/250000),(271003/500000)), ((791937/1000000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(11471/40000)⟩, ⟨8,6,false,(736549/1000000)⟩, ⟨9,7,false,(482223/1000000)⟩, ⟨10,9,false,(842143/1000000)⟩, ⟨11,9,true,(567691/1000000)⟩, ⟨12,4,true,(298393/500000)⟩, ⟨12,8,false,(728861/1000000)⟩, ⟨13,2,true,(298393/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31007/250000),(287063/500000)), ((123679/1000000),(545383/1000000)), ((298393/500000),(873497/1000000)), ((26531/62500),(34721/40000)), ((298393/500000),(873497/1000000)), ((26531/62500),(218993/250000)), ((11471/40000),(736549/1000000)), ((124013/1000000),(482223/1000000)), ((198269/400000),(728861/1000000)), ((567691/1000000),(842143/1000000)), ((204417/250000),1), ((132869/1000000),(31657/55000)), ((30917/250000),(271003/500000)), ((791937/1000000),1)]
def cutGroup2 : List Cut := [⟨13,4,false,(174717/200000)⟩, ⟨14,0,true,(124013/1000000)⟩, ⟨15,2,false,(873497/1000000)⟩, ⟨16,4,false,(873497/1000000)⟩, ⟨17,5,false,(218993/250000)⟩, ⟨18,0,false,(287063/500000)⟩, ⟨19,0,true,(31007/250000)⟩, ⟨20,1,true,(123679/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31007/250000),(287063/500000)), ((123679/1000000),(109039/200000)), ((298393/500000),(873387/1000000)), ((26531/62500),(433723/500000)), ((298393/500000),(873497/1000000)), ((26531/62500),(218993/250000)), ((11471/40000),(736549/1000000)), ((124013/1000000),(482223/1000000)), ((198269/400000),(728861/1000000)), ((567691/1000000),(842143/1000000)), ((817679/1000000),1), ((133507/1000000),(31657/55000)), ((123679/1000000),(270909/500000)), ((791947/1000000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(133507/1000000)⟩, ⟨21,12,true,(123679/1000000)⟩, ⟨1,1,false,(109039/200000)⟩, ⟨2,10,true,(817679/1000000)⟩, ⟨2,13,true,(791947/1000000)⟩, ⟨3,12,false,(270909/500000)⟩, ⟨4,2,false,(873387/1000000)⟩, ⟨5,3,false,(433723/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31007/250000),(287063/500000)), ((123679/1000000),(54209/100000)), ((298393/500000),(873387/1000000)), ((26531/62500),(433723/500000)), ((119483/200000),(873497/1000000)), ((26531/62500),(218993/250000)), ((144453/500000),(184089/250000)), ((7753/62500),(482199/1000000)), ((198269/400000),(364063/500000)), ((567691/1000000),(841971/1000000)), ((817679/1000000),1), ((133507/1000000),(31657/55000)), ((123679/1000000),(270909/500000)), ((791947/1000000),1)]
def cutGroup4 : List Cut := [⟨6,7,true,(7753/62500)⟩, ⟨22,1,false,(54209/100000)⟩, ⟨7,6,true,(144453/500000)⟩, ⟨8,6,false,(184089/250000)⟩, ⟨9,7,false,(482199/1000000)⟩, ⟨10,9,false,(841971/1000000)⟩, ⟨12,4,true,(119483/200000)⟩, ⟨12,8,false,(364063/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3877/31250),(71753/125000)), ((123679/1000000),(54209/100000)), ((119483/200000),(873287/1000000)), ((26531/62500),(433723/500000)), ((119483/200000),(873287/1000000)), ((26531/62500),(27373/31250)), ((144453/500000),(184089/250000)), ((7753/62500),(482199/1000000)), ((198269/400000),(364063/500000)), ((567691/1000000),(841971/1000000)), ((817679/1000000),1), ((133507/1000000),(31657/55000)), ((123679/1000000),(270909/500000)), ((791947/1000000),1)]
def cutGroup5 : List Cut := [⟨13,2,true,(119483/200000)⟩, ⟨13,4,false,(873387/1000000)⟩, ⟨14,0,true,(7753/62500)⟩, ⟨15,2,false,(873287/1000000)⟩, ⟨16,4,false,(873287/1000000)⟩, ⟨17,5,false,(27373/31250)⟩, ⟨18,0,false,(71753/125000)⟩, ⟨19,0,true,(3877/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3877/31250),(71753/125000)), ((123691/1000000),(54209/100000)), ((119483/200000),(174639/200000)), ((26531/62500),(43349/50000)), ((119483/200000),(873287/1000000)), ((26531/62500),(27373/31250)), ((144453/500000),(184089/250000)), ((7753/62500),(482199/1000000)), ((198269/400000),(364063/500000)), ((567691/1000000),(841971/1000000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]
def cutGroup6 : List Cut := [⟨20,1,true,(123691/1000000)⟩, ⟨0,11,true,(3351/25000)⟩, ⟨21,12,true,(123691/1000000)⟩, ⟨2,10,true,(817691/1000000)⟩, ⟨2,13,true,(395979/500000)⟩, ⟨3,12,false,(67701/125000)⟩, ⟨4,2,false,(174639/200000)⟩, ⟨5,3,false,(43349/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3877/31250),(71753/125000)), ((123691/1000000),(54183/100000)), ((119483/200000),(174639/200000)), ((26531/62500),(43349/50000)), ((149369/250000),(873287/1000000)), ((26531/62500),(27373/31250)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]
def cutGroup7 : List Cut := [⟨6,7,true,(62041/500000)⟩, ⟨22,1,false,(54183/100000)⟩, ⟨7,6,true,(57793/200000)⟩, ⟨8,6,false,(147231/200000)⟩, ⟨9,7,false,(482171/1000000)⟩, ⟨10,9,false,(42089/50000)⟩, ⟨12,4,true,(149369/250000)⟩, ⟨12,8,false,(181961/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62041/500000),(573939/1000000)), ((123691/1000000),(54183/100000)), ((149369/250000),(436557/500000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((26531/62500),(175181/200000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]
def cutGroup8 : List Cut := [⟨13,2,true,(149369/250000)⟩, ⟨13,4,false,(174639/200000)⟩, ⟨14,0,true,(62041/500000)⟩, ⟨15,2,false,(436557/500000)⟩, ⟨16,4,false,(436557/500000)⟩, ⟨17,5,false,(175181/200000)⟩, ⟨23,3,true,(424507/1000000)⟩, ⟨18,0,false,(573939/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨24,5,true,(424507/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmppmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmph
