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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmpl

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

def splitBox : Box := [((31/251),(31657/55000)), ((31/251),(17149/31250)), ((14101/31250),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((16577/62500),(73941/100000)), ((31/251),(241291/500000)), ((50387/200000),(198269/400000)), ((258709/500000),(220/251)), ((163501/200000),1), ((31/251),(31657/55000)), ((31/251),(552791/1000000)), ((79179/100000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-259613976009/2761000000000))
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
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-802078651/6300100000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-93223323391/3921875000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-40000071007899/276100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-112330489471/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4064109541459/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-42783/15687500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1213272773/2200000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (34695067/62750000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (37365519/100400000)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (201789981/630010000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,7,9) true (37365519/100400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((37365519/100400000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1245386565983/5522000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1245386565983/5522000000000))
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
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
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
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
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    signed_clause hs C83.terms (by simpa [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [52, 42, 33], ⟨349, true, (411531/1000000)⟩⟩, ⟨.polynomial 1, [89, 81, 87, 84, 24], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [88, 57, 86, 61, 15], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [69, 63, 66, 65, 18], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [54, 47, 53, 52, 9], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [69, 43, 68, 44, 20], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [59, 45, 57, 47, 15], ⟨148, true, (23663/200000)⟩⟩, ⟨.polynomial 7, [90, 68, 85, 80, 30], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (23663/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (411531/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 44, 83, 75, 20], ⟨14, true, (118447/1000000)⟩⟩, ⟨.polynomial 9, [7, 40, 84, 59, 14], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [81, 35, 66, 52, 21], ⟨378, true, (139437/1000000)⟩⟩, ⟨.polynomial 11, [92, 50, 88, 62, 18], ⟨48, true, (50531/500000)⟩⟩, ⟨.polynomial 12, [82, 6, 67, 63, 16], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [10, 49, 88, 76, 31], ⟨129, true, (56367/500000)⟩⟩, ⟨.polynomial 14, [83, 39, 69, 56, 18], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [75, 9, 70, 53, 29], ⟨589, true, (107401/1000000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (107401/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (50531/500000)⟩, ⟨378, true, (139437/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (118447/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 84, 0, 82, 45, 3, 30], ⟨568, true, (13453/100000)⟩⟩, ⟨.polynomial 17, [52, 14, 91, 80, 5, 13, 27], ⟨46, true, (25049/250000)⟩⟩, ⟨.polynomial 18, [55, 73, 52, 4, 11, 3, 32], ⟨178, true, (1033/10000)⟩⟩, ⟨.polynomial 19, [87, 62, 81, 18, 85, 68, 35], ⟨456, true, (1871/15625)⟩⟩, ⟨.polynomial 20, [86, 62, 78, 19, 85, 63, 36], ⟨467, true, (24193/250000)⟩⟩, ⟨.polynomial 21, [108, 58, 82, 12, 99, 88, 24], ⟨27, true, (132793/1000000)⟩⟩, ⟨.polynomial 22, [105, 59, 12, 74, 20, 62, 30], ⟨47, true, (56319/500000)⟩⟩, ⟨.polynomial 23, [18, 98, 102, 69, 105, 54, 44], ⟨169, true, (7037/62500)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (7037/62500)⟩, ⟨47, true, (56319/500000)⟩, ⟨27, true, (132793/1000000)⟩, ⟨467, true, (24193/250000)⟩, ⟨456, true, (1871/15625)⟩, ⟨178, true, (1033/10000)⟩, ⟨46, true, (25049/250000)⟩, ⟨568, true, (13453/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 98, 14, 68, 22, 7, 45], ⟨168, true, (101359/1000000)⟩⟩, ⟨.polynomial 25, [3, 103, 86], ⟨25, true, (318793/1000000)⟩⟩, ⟨.polynomial 26, [3, 104, 66], ⟨45, true, (149319/500000)⟩⟩, ⟨.polynomial 27, [99, 89, 22], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 28, [100, 24, 71], ⟨239, true, (317143/1000000)⟩⟩, ⟨.polynomial 29, [95, 91, 9], ⟨245, true, (19109/62500)⟩⟩, ⟨.polynomial 30, [96, 88, 9], ⟨247, true, (70693/250000)⟩⟩, ⟨.polynomial 31, [92, 16, 59], ⟨259, true, (317143/1000000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (317143/1000000)⟩, ⟨247, true, (70693/250000)⟩, ⟨245, true, (19109/62500)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (149319/500000)⟩, ⟨25, true, (318793/1000000)⟩, ⟨168, true, (101359/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 74, 60], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 33, [81, 76, 9], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 34, [23, 76, 59], ⟨389, true, (325437/1000000)⟩⟩, ⟨.polynomial 35, [76], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 36, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [61, 103, 19, 122, 60, 56], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 104, 20, 123, 119, 108, 89], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 100, 117, 17, 122, 11], ⟨357, true, (34071/250000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (325437/1000000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (317143/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (325437/1000000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨247, true, (70693/250000)⟩, ⟨245, true, (19109/62500)⟩, ⟨239, true, (317143/1000000)⟩, ⟨45, true, (149319/500000)⟩, ⟨25, true, (318793/1000000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨47, true, (56319/500000)⟩, ⟨27, true, (132793/1000000)⟩, ⟨178, true, (1033/10000)⟩, ⟨46, true, (25049/250000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (50531/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (118447/1000000)⟩, ⟨148, true, (23663/200000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨349, true, (411531/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 25, 26, 27, 28, 30, 31, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 106, 107, 110, 112, 114, 115, 116, 118, 119, 122, 123, 124, 125, 126, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 78, 88, 16, 22, 21, 61], ⟨478, true, (48043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [47, 77, 86, 94, 13, 11, 62], ⟨456, true, (803/5000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 78, 87, 95, 17, 11, 1], ⟨467, true, (32231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 30, 92, 93, 89, 9, 58], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 5, 89, 94, 91, 71, 21], ⟨167, true, (124717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [48, 67, 93, 20, 91, 63, 60], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 4, 85, 87, 100, 30, 29], ⟨16, true, (98429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 5, 86, 88, 87, 15], ⟨269, true, (34071/250000)⟩⟩]
def state5 : List Endpoint := [⟨269, true, (34071/250000)⟩, ⟨16, true, (98429/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (124717/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (32231/250000)⟩, ⟨456, true, (803/5000)⟩, ⟨478, true, (48043/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [49, 6, 87, 89, 48, 68], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 66, 28, 18, 92, 79, 14], ⟨378, true, (41997/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [47, 60, 2, 86, 20, 71, 70], ⟨456, true, (160719/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 60, 30, 86, 21, 72, 71], ⟨457, true, (115573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 68, 79, 12, 107, 25, 106], ⟨27, true, (20609/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [48, 27, 14, 81, 108, 107, 105], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 10, 79, 82, 83, 21], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [49, 11, 80, 83, 85, 40, 41], ⟨468, true, (49087/500000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (49087/500000)⟩, ⟨356, true, (34071/250000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (20609/125000)⟩, ⟨457, true, (115573/1000000)⟩, ⟨456, true, (160719/1000000)⟩, ⟨378, true, (41997/250000)⟩, ⟨469, false, (627687/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 65, 80, 6, 27, 90], ⟨279, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 73, 76, 5, 35, 106, 10], ⟨67, true, (12789/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 12, 75, 77, 2, 32, 68], ⟨678, true, (25581/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 70, 76, 16, 43, 12, 105], ⟨17, true, (48787/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [49, 69, 14, 37, 83, 81, 80], ⟨457, true, (118069/1000000)⟩⟩, ⟨.polynomial 37, [112, 64], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 38, [9, 110, 100], ⟨25, true, (43859/125000)⟩⟩, ⟨.polynomial 39, [9, 108, 99], ⟨28, true, (304069/1000000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (304069/1000000)⟩, ⟨25, true, (43859/125000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (48787/500000)⟩, ⟨678, true, (25581/200000)⟩, ⟨67, true, (12789/100000)⟩, ⟨279, true, (34071/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨28, true, (304069/1000000)⟩, ⟨25, true, (43859/125000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (48787/500000)⟩, ⟨678, true, (25581/200000)⟩, ⟨67, true, (12789/100000)⟩, ⟨279, true, (34071/250000)⟩, ⟨468, true, (49087/500000)⟩, ⟨356, true, (34071/250000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (20609/125000)⟩, ⟨456, true, (160719/1000000)⟩, ⟨378, true, (41997/250000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (124717/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (32231/250000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨47, true, (56319/500000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨349, true, (411531/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 38, 39, 44, 45, 47, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [81, 6, 62], ⟨37, true, (31389/100000)⟩⟩, ⟨.polynomial 41, [82, 79, 22], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 42, [28, 82, 5], ⟨45, true, (323707/1000000)⟩⟩, ⟨.polynomial 43, [83, 9, 56], ⟨56, true, (31389/100000)⟩⟩, ⟨.polynomial 44, [81, 76, 13], ⟨235, true, (80571/250000)⟩⟩, ⟨.polynomial 45, [82, 20, 66], ⟨239, true, (80571/250000)⟩⟩, ⟨.polynomial 46, [80, 78, 18], ⟨245, true, (346719/1000000)⟩⟩, ⟨.polynomial 47, [81, 77, 26], ⟨247, true, (78731/250000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (78731/250000)⟩, ⟨245, true, (346719/1000000)⟩, ⟨239, true, (80571/250000)⟩, ⟨235, true, (80571/250000)⟩, ⟨56, true, (31389/100000)⟩, ⟨45, true, (323707/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (31389/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [79, 15, 59], ⟨259, true, (80571/250000)⟩⟩, ⟨.polynomial 49, [29, 69, 60], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 50, [73, 72, 27], ⟨137, true, (310717/1000000)⟩⟩, ⟨.polynomial 51, [74, 32, 36], ⟨138, true, (78107/250000)⟩⟩, ⟨.polynomial 52, [75, 73, 30], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 53, [26, 73, 62], ⟨389, true, (88497/250000)⟩⟩, ⟨.polynomial 54, [17, 71, 69], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [72, 71, 31], ⟨149, true, (304069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (88497/250000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (78107/250000)⟩, ⟨137, true, (310717/1000000)⟩, ⟨359, true, (80571/250000)⟩, ⟨259, true, (80571/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [21, 66, 65], ⟨689, true, (62781/200000)⟩⟩, ⟨.polynomial 1, [101, 46, 100, 99, 64], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [101, 87, 18, 45, 58], ⟨29, true, (117737/1000000)⟩⟩, ⟨.polynomial 57, [95, 92, 13, 47, 57], ⟨234, true, (113287/1000000)⟩⟩, ⟨.polynomial 3, [94, 11, 93, 92, 62], ⟨269, true, (136977/1000000)⟩⟩, ⟨.polynomial 58, [89, 9, 86, 85, 45], ⟨358, true, (28607/200000)⟩⟩, ⟨.polynomial 4, [86, 83, 12, 85, 58], ⟨356, true, (136977/1000000)⟩⟩, ⟨.polynomial 59, [25, 82, 20, 88, 46], ⟨48, true, (196527/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (196527/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨234, true, (113287/1000000)⟩, ⟨29, true, (117737/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (62781/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [4, 83, 17, 89, 47], ⟨248, true, (27961/200000)⟩⟩, ⟨.polynomial 6, [92, 84, 90, 10, 48], ⟨148, true, (110701/500000)⟩⟩, ⟨.polynomial 61, [91, 84, 56, 85, 49], ⟨489, true, (153337/1000000)⟩⟩, ⟨.polynomial 7, [109, 98, 107, 22, 74], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 62, [110, 82, 57, 18, 65], ⟨59, true, (113287/1000000)⟩⟩, ⟨.polynomial 63, [93, 88, 7, 14, 61], ⟨345, true, (25743/200000)⟩⟩, ⟨.polynomial 64, [8, 88, 20, 89, 53], ⟨589, true, (7071/50000)⟩⟩, ⟨.polynomial 8, [114, 15, 110, 106, 70], ⟨14, true, (30667/250000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (30667/250000)⟩, ⟨589, true, (7071/50000)⟩, ⟨345, true, (25743/200000)⟩, ⟨59, true, (113287/1000000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (153337/1000000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (27961/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [14, 86, 111, 96, 68], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 14, [27, 82, 102, 93, 68], ⟨279, true, (136977/1000000)⟩⟩, ⟨.polynomial 65, [107, 83, 0, 7, 72], ⟨479, true, (97599/1000000)⟩⟩, ⟨.polynomial 66, [94, 34, 13, 61, 100, 115, 58], ⟨78, true, (176313/1000000)⟩⟩, ⟨.polynomial 16, [19, 29, 5, 110, 88, 11, 77], ⟨568, true, (574/3125)⟩⟩, ⟨.polynomial 67, [96, 114, 15, 111, 102, 109, 60], ⟨268, true, (1/10)⟩⟩, ⟨.polynomial 17, [46, 19, 116, 111, 14, 17, 76], ⟨46, true, (3673/31250)⟩⟩, ⟨.polynomial 68, [35, 26, 91, 21, 10, 102, 76], ⟨69, true, (42443/250000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (42443/250000)⟩, ⟨46, true, (3673/31250)⟩, ⟨268, true, (1/10)⟩, ⟨568, true, (574/3125)⟩, ⟨78, true, (176313/1000000)⟩, ⟨479, true, (97599/1000000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (21621/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨69, true, (42443/250000)⟩, ⟨46, true, (3673/31250)⟩, ⟨268, true, (1/10)⟩, ⟨568, true, (574/3125)⟩, ⟨78, true, (176313/1000000)⟩, ⟨479, true, (97599/1000000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (30667/250000)⟩, ⟨345, true, (25743/200000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (153337/1000000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (27961/200000)⟩, ⟨48, true, (196527/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (62781/200000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (88497/250000)⟩, ⟨139, true, (172221/500000)⟩, ⟨137, true, (310717/1000000)⟩, ⟨247, true, (78731/250000)⟩, ⟨245, true, (346719/1000000)⟩, ⟨56, true, (31389/100000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (43859/125000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (48787/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (20609/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 29, 32, 33, 36, 38, 41, 43, 44, 50, 51, 54, 56, 61, 62, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [13, 66, 11, 81, 77, 35, 45], ⟨346, true, (124589/1000000)⟩⟩, ⟨.polynomial 22, [87, 63, 8, 72, 19, 30, 45], ⟨47, true, (116011/1000000)⟩⟩, ⟨.polynomial 70, [15, 59, 13, 77, 75, 31, 49], ⟨578, true, (124589/1000000)⟩⟩, ⟨.polynomial 71, [67, 26, 19, 65, 73, 64, 40], ⟨178, true, (166169/1000000)⟩⟩, ⟨.polynomial 24, [73, 86, 11, 39, 22, 7, 55], ⟨168, true, (55423/500000)⟩⟩, ⟨.polynomial 72, [36, 6, 83], ⟨24, true, (65721/200000)⟩⟩, ⟨.polynomial 26, [4, 90, 35], ⟨45, true, (8177/25000)⟩⟩, ⟨.polynomial 27, [88, 83, 22], ⟨235, true, (322977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (322977/1000000)⟩, ⟨45, true, (8177/25000)⟩, ⟨24, true, (65721/200000)⟩, ⟨168, true, (55423/500000)⟩, ⟨178, true, (166169/1000000)⟩, ⟨578, true, (124589/1000000)⟩, ⟨47, true, (116011/1000000)⟩, ⟨346, true, (124589/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [89, 25, 74], ⟨239, true, (322977/1000000)⟩⟩, ⟨.polynomial 31, [84, 15, 66], ⟨259, true, (322977/1000000)⟩⟩, ⟨.polynomial 73, [81, 75, 15], ⟨349, true, (41613/100000)⟩⟩, ⟨.polynomial 32, [21, 76, 68], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 74, [8, 46, 67], ⟨189, true, (188619/500000)⟩⟩, ⟨.polynomial 75, [71, 49], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 35, [34], ⟨134, false, (695931/1000000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (174257/200000)⟩⟩]
def state14 : List Endpoint := [⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨189, true, (188619/500000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (41613/100000)⟩, ⟨259, true, (322977/1000000)⟩, ⟨239, true, (322977/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 94, 17, 47, 43, 96, 86], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 92, 101, 49, 103, 9], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 93, 102, 50, 32, 31, 82], ⟨478, true, (56631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 21, 101, 50, 12, 44, 83], ⟨456, true, (174663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 22, 102, 51, 28, 99, 32], ⟨146, true, (47919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 23, 103, 52, 19, 45, 2], ⟨467, true, (146323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 37, 48, 107, 105, 44, 82], ⟨169, true, (91523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 6, 105, 108, 53, 46, 19], ⟨167, true, (28619/200000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (28619/200000)⟩, ⟨169, true, (91523/500000)⟩, ⟨467, true, (146323/1000000)⟩, ⟨146, true, (47919/250000)⟩, ⟨456, true, (174663/1000000)⟩, ⟨478, true, (56631/500000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 21, 28, 108, 107, 84, 11], ⟨179, true, (61579/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 5, 101, 103, 112, 33, 32], ⟨16, true, (49517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 6, 102, 104, 103, 16], ⟨269, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 32, 33, 51, 107, 97, 48], ⟨378, true, (46693/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 47, 1, 30, 53, 92, 91], ⟨456, true, (91933/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 97, 28, 117, 23, 116], ⟨26, true, (31121/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 91, 53, 12, 118, 58, 117], ⟨27, true, (92481/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [74, 8, 97, 99, 100, 19], ⟨356, true, (13707/100000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (13707/100000)⟩, ⟨27, true, (92481/500000)⟩, ⟨26, true, (31121/250000)⟩, ⟨456, true, (91933/500000)⟩, ⟨378, true, (46693/250000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (49517/500000)⟩, ⟨179, true, (61579/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨356, true, (13707/100000)⟩, ⟨27, true, (92481/500000)⟩, ⟨26, true, (31121/250000)⟩, ⟨456, true, (91933/500000)⟩, ⟨378, true, (46693/250000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (49517/500000)⟩, ⟨179, true, (61579/500000)⟩, ⟨167, true, (28619/200000)⟩, ⟨169, true, (91523/500000)⟩, ⟨467, true, (146323/1000000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨349, true, (41613/100000)⟩, ⟨239, true, (322977/1000000)⟩, ⟨168, true, (55423/500000)⟩, ⟨178, true, (166169/1000000)⟩, ⟨578, true, (124589/1000000)⟩, ⟨47, true, (116011/1000000)⟩, ⟨69, true, (42443/250000)⟩, ⟨479, true, (97599/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (30667/250000)⟩, ⟨345, true, (25743/200000)⟩, ⟨489, true, (153337/1000000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (27961/200000)⟩, ⟨689, true, (62781/200000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨56, true, (31389/100000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 21, 23, 27, 28, 29, 30, 32, 37, 39, 40, 41, 43, 44, 45, 51, 52, 58, 65, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [40, 9, 62, 64, 66, 28, 27], ⟨468, true, (59219/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [41, 10, 63, 65, 14, 57], ⟨156, false, (623883/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [41, 53, 63, 6, 19, 71], ⟨279, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 10, 26, 61, 2, 21, 33], ⟨678, true, (145279/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [37, 56, 27, 14, 29, 10, 83], ⟨17, true, (98333/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 13, 60, 62, 65, 33, 4], ⟨478, true, (28983/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [42, 25, 26, 63, 38, 12, 84], ⟨67, true, (137627/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [42, 58, 14, 26, 38, 67, 66], ⟨457, true, (15181/125000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (15181/125000)⟩, ⟨67, true, (137627/1000000)⟩, ⟨478, true, (28983/250000)⟩, ⟨17, true, (98333/1000000)⟩, ⟨678, true, (145279/1000000)⟩, ⟨279, true, (13707/100000)⟩, ⟨156, false, (623883/1000000)⟩, ⟨468, true, (59219/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [9, 88, 79], ⟨25, true, (185481/500000)⟩⟩, ⟨.polynomial 40, [90, 2, 72], ⟨37, true, (323627/1000000)⟩⟩, ⟨.polynomial 41, [91, 88, 22], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 43, [91, 4, 66], ⟨56, true, (323627/1000000)⟩⟩, ⟨.polynomial 44, [89, 84, 12], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 45, [90, 18, 75], ⟨239, true, (32307/100000)⟩⟩, ⟨.polynomial 46, [88, 86, 17], ⟨245, true, (184933/500000)⟩⟩, ⟨.polynomial 47, [89, 85, 25], ⟨247, true, (332323/1000000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (332323/1000000)⟩, ⟨245, true, (184933/500000)⟩, ⟨239, true, (32307/100000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (323627/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (323627/1000000)⟩, ⟨25, true, (185481/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [87, 13, 69], ⟨259, true, (32307/100000)⟩⟩, ⟨.polynomial 49, [28, 78, 70], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 50, [82, 81, 26], ⟨137, true, (65819/200000)⟩⟩, ⟨.polynomial 51, [83, 31, 37], ⟨138, true, (162647/500000)⟩⟩, ⟨.polynomial 52, [84, 82, 29], ⟨139, true, (184523/500000)⟩⟩, ⟨.polynomial 53, [25, 82, 72], ⟨389, true, (93193/250000)⟩⟩, ⟨.polynomial 54, [14, 80, 79], ⟨145, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [81, 46, 30], ⟨149, true, (313757/1000000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (313757/1000000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (93193/250000)⟩, ⟨139, true, (184523/500000)⟩, ⟨138, true, (162647/500000)⟩, ⟨137, true, (65819/200000)⟩, ⟨359, true, (32307/100000)⟩, ⟨259, true, (32307/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 76, [81, 79, 32], ⟨156, true, (65819/200000)⟩⟩, ⟨.polynomial 56, [21, 77, 76], ⟨689, true, (331279/1000000)⟩⟩, ⟨.polynomial 1, [110, 50, 109, 108, 75], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 57, [103, 100, 13, 56, 68], ⟨234, true, (125167/1000000)⟩⟩, ⟨.polynomial 3, [102, 11, 101, 100, 72], ⟨269, true, (137083/1000000)⟩⟩, ⟨.polynomial 58, [55, 9, 95, 94, 43], ⟨358, true, (76453/500000)⟩⟩, ⟨.polynomial 4, [95, 92, 12, 94, 70], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 60, [3, 91, 16, 97, 65], ⟨248, true, (150451/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (150451/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (76453/500000)⟩, ⟨269, true, (137083/1000000)⟩, ⟨234, true, (125167/1000000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (331279/1000000)⟩, ⟨156, true, (65819/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [100, 92, 98, 9, 66], ⟨148, true, (222429/1000000)⟩⟩, ⟨.polynomial 61, [99, 92, 49, 93, 67], ⟨489, true, (30947/200000)⟩⟩, ⟨.polynomial 7, [116, 105, 114, 21, 83], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 63, [100, 95, 5, 12, 71], ⟨345, true, (66453/500000)⟩⟩, ⟨.polynomial 64, [6, 95, 18, 96, 70], ⟨589, true, (144659/1000000)⟩⟩, ⟨.polynomial 8, [120, 13, 116, 112, 79], ⟨14, true, (1243/10000)⟩⟩, ⟨.polynomial 9, [11, 94, 117, 103, 78], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 14, [25, 90, 108, 100, 78], ⟨279, true, (137083/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (1243/10000)⟩, ⟨589, true, (144659/1000000)⟩, ⟨345, true, (66453/500000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (30947/200000)⟩, ⟨148, true, (222429/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (1243/10000)⟩, ⟨589, true, (144659/1000000)⟩, ⟨345, true, (66453/500000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (30947/200000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (150451/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (76453/500000)⟩, ⟨269, true, (137083/1000000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (331279/1000000)⟩, ⟨156, true, (65819/200000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (93193/250000)⟩, ⟨139, true, (184523/500000)⟩, ⟨137, true, (65819/200000)⟩, ⟨247, true, (332323/1000000)⟩, ⟨245, true, (184933/500000)⟩, ⟨56, true, (323627/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (323627/1000000)⟩, ⟨25, true, (185481/500000)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (28983/250000)⟩, ⟨17, true, (98333/1000000)⟩, ⟨678, true, (145279/1000000)⟩, ⟨27, true, (92481/500000)⟩, ⟨26, true, (31121/250000)⟩, ⟨456, true, (91933/500000)⟩, ⟨179, true, (61579/500000)⟩, ⟨467, true, (146323/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨47, true, (116011/1000000)⟩, ⟨69, true, (42443/250000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 41, 42, 43, 47, 50, 52, 53, 55, 61, 62, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [78, 56, 0, 6, 46], ⟨479, true, (24459/250000)⟩⟩, ⟨.polynomial 77, [9, 39, 7, 31, 79, 84, 47], ⟨46, true, (62377/500000)⟩⟩, ⟨.polynomial 66, [67, 25, 12, 39, 73, 87, 42], ⟨78, true, (184591/1000000)⟩⟩, ⟨.polynomial 16, [16, 23, 6, 82, 62, 11, 51], ⟨568, true, (203033/1000000)⟩⟩, ⟨.polynomial 78, [74, 34, 5, 86, 16, 81, 56], ⟨126, true, (121507/1000000)⟩⟩, ⟨.polynomial 67, [70, 87, 15, 84, 76, 82, 45], ⟨268, true, (103/1000)⟩⟩, ⟨.polynomial 68, [27, 23, 65, 18, 42, 75, 41], ⟨69, true, (5753/31250)⟩⟩, ⟨.polynomial 69, [15, 74, 13, 89, 85, 41, 53], ⟨346, true, (128543/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (128543/1000000)⟩, ⟨69, true, (5753/31250)⟩, ⟨268, true, (103/1000)⟩, ⟨126, true, (121507/1000000)⟩, ⟨568, true, (203033/1000000)⟩, ⟨78, true, (184591/1000000)⟩, ⟨46, true, (62377/500000)⟩, ⟨479, true, (24459/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [95, 71, 9, 80, 20, 33, 43], ⟨47, true, (11713/100000)⟩⟩, ⟨.polynomial 70, [17, 67, 15, 85, 83, 34, 57], ⟨578, true, (128543/1000000)⟩⟩, ⟨.polynomial 71, [75, 28, 20, 73, 81, 72, 50], ⟨178, true, (34951/200000)⟩⟩, ⟨.polynomial 24, [81, 94, 12, 45, 23, 7, 63], ⟨168, true, (113659/1000000)⟩⟩, ⟨.polynomial 72, [42, 10, 91], ⟨24, true, (171119/500000)⟩⟩, ⟨.polynomial 79, [99, 11, 5], ⟨34, true, (346297/1000000)⟩⟩, ⟨.polynomial 27, [96, 91, 23], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 28, [97, 26, 82], ⟨239, true, (323083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (323083/1000000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨34, true, (346297/1000000)⟩, ⟨24, true, (171119/500000)⟩, ⟨168, true, (113659/1000000)⟩, ⟨178, true, (34951/200000)⟩, ⟨578, true, (128543/1000000)⟩, ⟨47, true, (11713/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [92, 16, 74], ⟨259, true, (323083/1000000)⟩⟩, ⟨.polynomial 80, [12, 11, 5], ⟨128, true, (169083/500000)⟩⟩, ⟨.polynomial 81, [93, 12, 46], ⟨278, true, (341279/1000000)⟩⟩, ⟨.polynomial 73, [91, 85, 18], ⟨349, true, (416367/1000000)⟩⟩, ⟨.polynomial 32, [25, 86, 78], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 82, [54, 20, 78], ⟨469, true, (337159/1000000)⟩⟩, ⟨.polynomial 74, [11, 54, 78], ⟨189, true, (390913/1000000)⟩⟩, ⟨.polynomial 83, [24], ⟨13, true, (10811/100000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (10811/100000)⟩, ⟨189, true, (390913/1000000)⟩, ⟨469, true, (337159/1000000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (416367/1000000)⟩, ⟨278, true, (341279/1000000)⟩, ⟨128, true, (169083/500000)⟩, ⟨259, true, (323083/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [39], ⟨134, false, (86569/125000)⟩⟩, ⟨.polynomial 36, [29], ⟨135, false, (433547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 105, 24, 56, 48, 107, 97], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 103, 112, 56, 114, 12], ⟨357, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 22, 111, 58, 30, 108, 35], ⟨146, true, (97007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 23, 112, 59, 20, 48, 55], ⟨467, true, (151109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 39, 51, 116, 114, 47, 91], ⟨169, true, (48731/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [82, 4, 114, 117, 58, 49, 20], ⟨167, true, (73983/500000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (73983/500000)⟩, ⟨169, true, (48731/250000)⟩, ⟨467, true, (151109/1000000)⟩, ⟨146, true, (97007/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (433547/500000)⟩, ⟨134, false, (86569/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 22, 29, 117, 116, 93, 9], ⟨179, true, (124609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 64, 110, 112, 121, 35, 34], ⟨16, true, (19851/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [83, 65, 111, 113, 112, 17], ⟨269, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [83, 13, 0, 114, 116, 106, 51], ⟨368, true, (24537/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 35, 36, 55, 117, 107, 52], ⟨378, true, (7963/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 50, 2, 31, 57, 102, 101], ⟨456, true, (49411/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 94, 38, 19, 58, 103, 102], ⟨457, true, (15297/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 10, 108, 31, 128, 26, 127], ⟨26, true, (126469/1000000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (126469/1000000)⟩, ⟨457, true, (15297/125000)⟩, ⟨456, true, (49411/250000)⟩, ⟨378, true, (7963/40000)⟩, ⟨368, true, (24537/200000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (19851/200000)⟩, ⟨179, true, (124609/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨26, true, (126469/1000000)⟩, ⟨457, true, (15297/125000)⟩, ⟨456, true, (49411/250000)⟩, ⟨378, true, (7963/40000)⟩, ⟨368, true, (24537/200000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (19851/200000)⟩, ⟨179, true, (124609/1000000)⟩, ⟨167, true, (73983/500000)⟩, ⟨169, true, (48731/250000)⟩, ⟨467, true, (151109/1000000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433547/500000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (416367/1000000)⟩, ⟨128, true, (169083/500000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨34, true, (346297/1000000)⟩, ⟨168, true, (113659/1000000)⟩, ⟨178, true, (34951/200000)⟩, ⟨578, true, (128543/1000000)⟩, ⟨47, true, (11713/100000)⟩, ⟨69, true, (5753/31250)⟩, ⟨479, true, (24459/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (1243/10000)⟩, ⟨345, true, (66453/500000)⟩, ⟨489, true, (30947/200000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (150451/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨689, true, (331279/1000000)⟩, ⟨156, true, (65819/200000)⟩, ⟨137, true, (65819/200000)⟩, ⟨56, true, (323627/1000000)⟩, ⟨25, true, (185481/500000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 22, 24, 26, 28, 29, 30, 31, 33, 39, 41, 42, 44, 46, 47, 48, 49, 53, 54, 58, 61, 64, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 34, 68, 32, 40, 43], ⟨456, false, (102883/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 62, 36, 12, 89, 38, 88], ⟨27, true, (198497/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 11, 68, 70, 71, 17], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [48, 12, 69, 71, 73, 33, 32], ⟨468, true, (23753/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 59, 69, 7, 22, 77], ⟨279, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 12, 30, 67, 1, 25, 38], ⟨678, true, (74963/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [45, 62, 31, 16, 33, 12, 89], ⟨17, true, (24653/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 28, 29, 68, 43, 13, 89], ⟨67, true, (17747/125000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (17747/125000)⟩, ⟨17, true, (24653/250000)⟩, ⟨678, true, (74963/500000)⟩, ⟨279, true, (27417/200000)⟩, ⟨468, true, (23753/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (198497/1000000)⟩, ⟨456, false, (102883/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [6, 92, 83], ⟨25, true, (384497/1000000)⟩⟩, ⟨.polynomial 40, [94, 1, 76], ⟨37, true, (40997/125000)⟩⟩, ⟨.polynomial 42, [33, 94, 11], ⟨45, true, (166253/500000)⟩⟩, ⟨.polynomial 43, [95, 3, 70], ⟨56, true, (40997/125000)⟩⟩, ⟨.polynomial 45, [93, 17, 78], ⟨239, true, (64617/200000)⟩⟩, ⟨.polynomial 46, [91, 89, 15], ⟨245, true, (95911/250000)⟩⟩, ⟨.polynomial 47, [92, 88, 24], ⟨247, true, (337109/1000000)⟩⟩, ⟨.polynomial 49, [26, 80, 72], ⟨359, true, (64617/200000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (64617/200000)⟩, ⟨247, true, (337109/1000000)⟩, ⟨245, true, (95911/250000)⟩, ⟨239, true, (64617/200000)⟩, ⟨56, true, (40997/125000)⟩, ⟨45, true, (166253/500000)⟩, ⟨37, true, (40997/125000)⟩, ⟨25, true, (384497/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [84, 83, 24], ⟨137, true, (166983/500000)⟩⟩, ⟨.polynomial 51, [85, 21, 37], ⟨138, true, (5146/15625)⟩⟩, ⟨.polynomial 52, [86, 84, 27], ⟨139, true, (95231/250000)⟩⟩, ⟨.polynomial 53, [22, 84, 74], ⟨389, true, (15403/40000)⟩⟩, ⟨.polynomial 54, [21, 82, 81], ⟨145, true, (38547/125000)⟩⟩, ⟨.polynomial 55, [83, 46, 28], ⟨149, true, (63089/200000)⟩⟩, ⟨.polynomial 84, [32, 47, 78], ⟨469, true, (68389/200000)⟩⟩, ⟨.polynomial 76, [84, 82, 31], ⟨156, true, (166983/500000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (166983/500000)⟩, ⟨469, true, (68389/200000)⟩, ⟨149, true, (63089/200000)⟩, ⟨145, true, (38547/125000)⟩, ⟨389, true, (15403/40000)⟩, ⟨139, true, (95231/250000)⟩, ⟨138, true, (5146/15625)⟩, ⟨137, true, (166983/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [45, 31, 79], ⟨189, true, (98091/250000)⟩⟩, ⟨.polynomial 56, [19, 81, 80], ⟨689, true, (167963/500000)⟩⟩, ⟨.polynomial 57, [106, 103, 13, 57, 72], ⟨234, true, (64547/500000)⟩⟩, ⟨.polynomial 58, [55, 9, 97, 96, 40], ⟨358, true, (78199/500000)⟩⟩, ⟨.polynomial 59, [47, 92, 17, 98, 68], ⟨48, true, (103151/500000)⟩⟩, ⟨.polynomial 60, [2, 93, 15, 99, 69], ⟨248, true, (19479/125000)⟩⟩, ⟨.polynomial 6, [102, 94, 100, 9, 70], ⟨148, true, (222711/1000000)⟩⟩, ⟨.polynomial 61, [101, 94, 47, 95, 71], ⟨489, true, (154807/1000000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (154807/1000000)⟩, ⟨148, true, (222711/1000000)⟩, ⟨248, true, (19479/125000)⟩, ⟨48, true, (103151/500000)⟩, ⟨358, true, (78199/500000)⟩, ⟨234, true, (64547/500000)⟩, ⟨689, true, (167963/500000)⟩, ⟨189, true, (98091/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨489, true, (154807/1000000)⟩, ⟨148, true, (222711/1000000)⟩, ⟨248, true, (19479/125000)⟩, ⟨48, true, (103151/500000)⟩, ⟨358, true, (78199/500000)⟩, ⟨689, true, (167963/500000)⟩, ⟨189, true, (98091/250000)⟩, ⟨156, true, (166983/500000)⟩, ⟨469, true, (68389/200000)⟩, ⟨149, true, (63089/200000)⟩, ⟨145, true, (38547/125000)⟩, ⟨389, true, (15403/40000)⟩, ⟨139, true, (95231/250000)⟩, ⟨137, true, (166983/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (337109/1000000)⟩, ⟨245, true, (95911/250000)⟩, ⟨56, true, (40997/125000)⟩, ⟨37, true, (40997/125000)⟩, ⟨25, true, (384497/1000000)⟩, ⟨17, true, (24653/250000)⟩, ⟨678, true, (74963/500000)⟩, ⟨279, true, (27417/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (198497/1000000)⟩, ⟨456, false, (102883/250000)⟩, ⟨26, true, (126469/1000000)⟩, ⟨457, true, (15297/125000)⟩, ⟨456, true, (49411/250000)⟩, ⟨368, true, (24537/200000)⟩, ⟨179, true, (124609/1000000)⟩, ⟨467, true, (151109/1000000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433547/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨128, true, (169083/500000)⟩, ⟨47, true, (11713/100000)⟩, ⟨69, true, (5753/31250)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 39, 42, 43, 44, 46, 49, 55, 56, 58, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [69, 64, 4, 10, 41], ⟨345, true, (67179/500000)⟩⟩, ⟨.polynomial 64, [5, 64, 15, 65, 41], ⟨589, true, (5829/40000)⟩⟩, ⟨.polynomial 8, [89, 11, 85, 81, 49], ⟨14, true, (15573/125000)⟩⟩, ⟨.polynomial 86, [90, 9, 86, 38, 50], ⟨18, true, (30753/250000)⟩⟩, ⟨.polynomial 87, [82, 62, 80, 12, 29], ⟨269, true, (35081/250000)⟩⟩, ⟨.polynomial 65, [82, 60, 27, 5, 51], ⟨479, true, (12231/125000)⟩⟩, ⟨.polynomial 77, [8, 43, 6, 32, 83, 88, 52], ⟨46, true, (2011/15625)⟩⟩, ⟨.polynomial 66, [71, 25, 11, 43, 77, 91, 47], ⟨78, true, (187809/1000000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (187809/1000000)⟩, ⟨46, true, (2011/15625)⟩, ⟨479, true, (12231/125000)⟩, ⟨269, true, (35081/250000)⟩, ⟨18, true, (30753/250000)⟩, ⟨14, true, (15573/125000)⟩, ⟨589, true, (5829/40000)⟩, ⟨345, true, (67179/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [13, 24, 6, 86, 66, 10, 56], ⟨568, true, (212101/1000000)⟩⟩, ⟨.polynomial 78, [78, 35, 47, 90, 43, 85, 61], ⟨126, true, (61539/500000)⟩⟩, ⟨.polynomial 67, [74, 91, 14, 88, 80, 86, 50], ⟨268, true, (52031/500000)⟩⟩, ⟨.polynomial 68, [28, 23, 69, 45, 50, 79, 44], ⟨69, true, (19133/100000)⟩⟩, ⟨.polynomial 69, [14, 78, 12, 93, 89, 41, 58], ⟨346, true, (130101/1000000)⟩⟩, ⟨.polynomial 22, [99, 75, 51, 84, 47, 40, 46], ⟨47, true, (29453/250000)⟩⟩, ⟨.polynomial 70, [16, 71, 14, 89, 87, 41, 62], ⟨578, true, (2029/15625)⟩⟩, ⟨.polynomial 71, [79, 28, 19, 77, 85, 76, 55], ⟨178, true, (11081/62500)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (11081/62500)⟩, ⟨578, true, (2029/15625)⟩, ⟨47, true, (29453/250000)⟩, ⟨346, true, (130101/1000000)⟩, ⟨69, true, (19133/100000)⟩, ⟨268, true, (52031/500000)⟩, ⟨126, true, (61539/500000)⟩, ⟨568, true, (212101/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [85, 98, 54, 45, 50, 7, 68], ⟨168, true, (11493/100000)⟩⟩, ⟨.polynomial 72, [43, 10, 95], ⟨24, true, (348173/1000000)⟩⟩, ⟨.polynomial 79, [103, 11, 5], ⟨34, true, (70361/200000)⟩⟩, ⟨.polynomial 28, [100, 14, 85], ⟨239, true, (81581/250000)⟩⟩, ⟨.polynomial 80, [10, 9, 3], ⟨128, true, (34207/100000)⟩⟩, ⟨.polynomial 81, [95, 10, 42], ⟨278, true, (86747/250000)⟩⟩, ⟨.polynomial 73, [93, 87, 16], ⟨349, true, (416379/1000000)⟩⟩, ⟨.polynomial 82, [54, 17, 79], ⟨469, true, (341957/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (341957/1000000)⟩, ⟨349, true, (416379/1000000)⟩, ⟨278, true, (86747/250000)⟩, ⟨128, true, (34207/100000)⟩, ⟨239, true, (81581/250000)⟩, ⟨34, true, (70361/200000)⟩, ⟨24, true, (348173/1000000)⟩, ⟨168, true, (11493/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [8, 54, 79], ⟨189, true, (78981/200000)⟩⟩, ⟨.polynomial 35, [35], ⟨134, false, (86453/125000)⟩⟩, ⟨.polynomial 36, [25], ⟨135, false, (432821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 102, 111, 51, 30, 29, 91], ⟨478, true, (116739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 17, 110, 54, 25, 107, 29], ⟨146, true, (19459/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 18, 111, 55, 15, 44, 1], ⟨467, true, (152539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 53, 47, 115, 113, 42, 90], ⟨169, true, (100369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [82, 60, 113, 116, 51, 44, 15], ⟨167, true, (18669/125000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (18669/125000)⟩, ⟨169, true, (100369/500000)⟩, ⟨467, true, (152539/1000000)⟩, ⟨146, true, (19459/100000)⟩, ⟨478, true, (116739/1000000)⟩, ⟨135, false, (432821/500000)⟩, ⟨134, false, (86453/125000)⟩, ⟨189, true, (78981/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 17, 24, 116, 115, 92, 7], ⟨179, true, (125033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 61, 109, 111, 120, 30, 71], ⟨16, true, (99293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 10, 29, 112, 114, 104, 45], ⟨368, true, (12399/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 29, 57, 50, 115, 105, 46], ⟨378, true, (41067/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [82, 41, 31, 25, 52, 100, 99], ⟨456, true, (25549/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [83, 92, 59, 15, 53, 101, 100], ⟨457, true, (61919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 106, 25, 126, 20, 125], ⟨26, true, (7957/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 46, 107, 62, 79, 82], ⟨456, false, (20487/50000)⟩⟩]
def state35 : List Endpoint := [⟨456, false, (20487/50000)⟩, ⟨26, true, (7957/62500)⟩, ⟨457, true, (61919/500000)⟩, ⟨456, true, (25549/125000)⟩, ⟨378, true, (41067/200000)⟩, ⟨368, true, (12399/100000)⟩, ⟨16, true, (99293/1000000)⟩, ⟨179, true, (125033/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨456, false, (20487/50000)⟩, ⟨26, true, (7957/62500)⟩, ⟨457, true, (61919/500000)⟩, ⟨456, true, (25549/125000)⟩, ⟨378, true, (41067/200000)⟩, ⟨368, true, (12399/100000)⟩, ⟨16, true, (99293/1000000)⟩, ⟨179, true, (125033/1000000)⟩, ⟨167, true, (18669/125000)⟩, ⟨169, true, (100369/500000)⟩, ⟨467, true, (152539/1000000)⟩, ⟨135, false, (432821/500000)⟩, ⟨134, false, (86453/125000)⟩, ⟨349, true, (416379/1000000)⟩, ⟨128, true, (34207/100000)⟩, ⟨239, true, (81581/250000)⟩, ⟨34, true, (70361/200000)⟩, ⟨168, true, (11493/100000)⟩, ⟨178, true, (11081/62500)⟩, ⟨578, true, (2029/15625)⟩, ⟨47, true, (29453/250000)⟩, ⟨69, true, (19133/100000)⟩, ⟨479, true, (12231/125000)⟩, ⟨18, true, (30753/250000)⟩, ⟨345, true, (67179/500000)⟩, ⟨489, true, (154807/1000000)⟩, ⟨148, true, (222711/1000000)⟩, ⟨248, true, (19479/125000)⟩, ⟨689, true, (167963/500000)⟩, ⟨137, true, (166983/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨56, true, (40997/125000)⟩, ⟨25, true, (384497/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 19, 20, 21, 23, 24, 25, 26, 28, 34, 36, 39, 40, 41, 42, 45, 53, 54, 57, 59, 63, 72, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 59, 29, 34, 86, 32, 85], ⟨27, true, (205459/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [44, 10, 65, 67, 69, 27, 26], ⟨468, true, (118813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [44, 55, 65, 6, 37, 25, 83], ⟨17, true, (99081/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [45, 56, 66, 7, 18, 74], ⟨279, true, (137521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 11, 26, 64, 2, 21, 32], ⟨678, true, (151481/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 23, 24, 64, 36, 11, 85], ⟨67, true, (17951/125000)⟩⟩, ⟨.polynomial 38, [5, 88, 79], ⟨25, true, (391459/1000000)⟩⟩, ⟨.polynomial 40, [90, 1, 72], ⟨37, true, (41201/125000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (41201/125000)⟩, ⟨25, true, (391459/1000000)⟩, ⟨67, true, (17951/125000)⟩, ⟨678, true, (151481/1000000)⟩, ⟨279, true, (137521/1000000)⟩, ⟨17, true, (99081/1000000)⟩, ⟨468, true, (118813/1000000)⟩, ⟨27, true, (205459/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [28, 90, 10], ⟨45, true, (6693/20000)⟩⟩, ⟨.polynomial 43, [91, 3, 66], ⟨56, true, (41201/125000)⟩⟩, ⟨.polynomial 46, [86, 84, 13], ⟨245, true, (48799/125000)⟩⟩, ⟨.polynomial 47, [87, 83, 21], ⟨247, true, (338539/1000000)⟩⟩, ⟨.polynomial 50, [78, 77, 20], ⟨137, true, (41919/125000)⟩⟩, ⟨.polynomial 51, [79, 18, 30], ⟨138, true, (4149/12500)⟩⟩, ⟨.polynomial 52, [80, 78, 23], ⟨139, true, (193369/500000)⟩⟩, ⟨.polynomial 53, [19, 78, 68], ⟨389, true, (78267/200000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (78267/200000)⟩, ⟨139, true, (193369/500000)⟩, ⟨138, true, (4149/12500)⟩, ⟨137, true, (41919/125000)⟩, ⟨247, true, (338539/1000000)⟩, ⟨245, true, (48799/125000)⟩, ⟨56, true, (41201/125000)⟩, ⟨45, true, (6693/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [18, 76, 75], ⟨145, true, (154919/500000)⟩⟩, ⟨.polynomial 55, [77, 39, 24], ⟨149, true, (315881/1000000)⟩⟩, ⟨.polynomial 84, [28, 40, 72], ⟨469, true, (343387/1000000)⟩⟩, ⟨.polynomial 76, [78, 76, 27], ⟨156, true, (41919/125000)⟩⟩, ⟨.polynomial 85, [38, 27, 73], ⟨189, true, (395329/1000000)⟩⟩, ⟨.polynomial 56, [16, 75, 74], ⟨689, true, (337481/1000000)⟩⟩, ⟨.polynomial 57, [100, 97, 37, 49, 66], ⟨234, true, (131653/1000000)⟩⟩, ⟨.polynomial 58, [47, 9, 91, 90, 35], ⟨358, true, (157799/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (157799/1000000)⟩, ⟨234, true, (131653/1000000)⟩, ⟨689, true, (337481/1000000)⟩, ⟨189, true, (395329/1000000)⟩, ⟨156, true, (41919/125000)⟩, ⟨469, true, (343387/1000000)⟩, ⟨149, true, (315881/1000000)⟩, ⟨145, true, (154919/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [40, 86, 15, 92, 62], ⟨48, true, (52157/250000)⟩⟩, ⟨.polynomial 60, [2, 87, 14, 93, 63], ⟨248, true, (7933/50000)⟩⟩, ⟨.polynomial 6, [96, 88, 94, 9, 64], ⟨148, true, (55789/250000)⟩⟩, ⟨.polynomial 61, [95, 88, 40, 89, 65], ⟨489, true, (154811/1000000)⟩⟩, ⟨.polynomial 63, [95, 90, 4, 11, 67], ⟨345, true, (33787/250000)⟩⟩, ⟨.polynomial 64, [5, 90, 59, 91, 67], ⟨589, true, (146151/1000000)⟩⟩, ⟨.polynomial 8, [115, 12, 111, 107, 75], ⟨14, true, (124657/1000000)⟩⟩, ⟨.polynomial 86, [116, 10, 112, 45, 76], ⟨18, true, (124169/1000000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (124169/1000000)⟩, ⟨14, true, (124657/1000000)⟩, ⟨589, true, (146151/1000000)⟩, ⟨345, true, (33787/250000)⟩, ⟨489, true, (154811/1000000)⟩, ⟨148, true, (55789/250000)⟩, ⟨248, true, (7933/50000)⟩, ⟨48, true, (52157/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [108, 88, 106, 13, 32], ⟨269, true, (28253/200000)⟩⟩, ⟨.polynomial 65, [108, 86, 29, 5, 77], ⟨479, true, (48963/500000)⟩⟩, ⟨.polynomial 77, [8, 55, 6, 35, 109, 114, 78], ⟨46, true, (32689/250000)⟩⟩, ⟨.polynomial 66, [97, 27, 11, 55, 103, 117, 73], ⟨78, true, (189193/1000000)⟩⟩, ⟨.polynomial 16, [14, 25, 6, 112, 92, 10, 82], ⟨568, true, (8653/40000)⟩⟩, ⟨.polynomial 78, [104, 38, 73, 116, 72, 111, 87], ⟨126, true, (61873/500000)⟩⟩, ⟨.polynomial 67, [100, 117, 14, 114, 106, 112, 76], ⟨268, true, (104487/1000000)⟩⟩, ⟨.polynomial 68, [29, 24, 95, 74, 76, 105, 50], ⟨69, true, (194583/1000000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (194583/1000000)⟩, ⟨268, true, (104487/1000000)⟩, ⟨126, true, (61873/500000)⟩, ⟨568, true, (8653/40000)⟩, ⟨78, true, (189193/1000000)⟩, ⟨46, true, (32689/250000)⟩, ⟨479, true, (48963/500000)⟩, ⟨269, true, (28253/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨69, true, (194583/1000000)⟩, ⟨268, true, (104487/1000000)⟩, ⟨126, true, (61873/500000)⟩, ⟨568, true, (8653/40000)⟩, ⟨78, true, (189193/1000000)⟩, ⟨46, true, (32689/250000)⟩, ⟨479, true, (48963/500000)⟩, ⟨269, true, (28253/200000)⟩, ⟨18, true, (124169/1000000)⟩, ⟨14, true, (124657/1000000)⟩, ⟨345, true, (33787/250000)⟩, ⟨489, true, (154811/1000000)⟩, ⟨148, true, (55789/250000)⟩, ⟨248, true, (7933/50000)⟩, ⟨48, true, (52157/250000)⟩, ⟨358, true, (157799/1000000)⟩, ⟨689, true, (337481/1000000)⟩, ⟨156, true, (41919/125000)⟩, ⟨145, true, (154919/500000)⟩, ⟨389, true, (78267/200000)⟩, ⟨139, true, (193369/500000)⟩, ⟨137, true, (41919/125000)⟩, ⟨247, true, (338539/1000000)⟩, ⟨245, true, (48799/125000)⟩, ⟨56, true, (41201/125000)⟩, ⟨25, true, (391459/1000000)⟩, ⟨678, true, (151481/1000000)⟩, ⟨279, true, (137521/1000000)⟩, ⟨17, true, (99081/1000000)⟩, ⟨27, true, (205459/1000000)⟩, ⟨26, true, (7957/62500)⟩, ⟨457, true, (61919/500000)⟩, ⟨456, true, (25549/125000)⟩, ⟨368, true, (12399/100000)⟩, ⟨179, true, (125033/1000000)⟩, ⟨467, true, (152539/1000000)⟩, ⟨135, false, (432821/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 23, 24, 25, 27, 28, 29, 30, 33, 35, 36, 37, 39, 41, 42, 43, 45, 47, 50, 51, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [13, 69, 11, 84, 80, 33, 49], ⟨346, true, (65717/500000)⟩⟩, ⟨.polynomial 22, [90, 66, 42, 75, 41, 32, 37], ⟨47, true, (7387/62500)⟩⟩, ⟨.polynomial 70, [15, 62, 13, 80, 78, 33, 53], ⟨578, true, (65657/500000)⟩⟩, ⟨.polynomial 71, [70, 24, 18, 68, 76, 67, 46], ⟨178, true, (178143/1000000)⟩⟩, ⟨.polynomial 24, [76, 89, 45, 37, 44, 7, 59], ⟨168, true, (28903/250000)⟩⟩, ⟨.polynomial 72, [35, 10, 86], ⟨24, true, (87767/250000)⟩⟩, ⟨.polynomial 79, [94, 11, 5], ⟨34, true, (35519/100000)⟩⟩, ⟨.polynomial 28, [91, 14, 76], ⟨239, true, (65453/200000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (65453/200000)⟩, ⟨34, true, (35519/100000)⟩, ⟨24, true, (87767/250000)⟩, ⟨168, true, (28903/250000)⟩, ⟨178, true, (178143/1000000)⟩, ⟨578, true, (65657/500000)⟩, ⟨47, true, (7387/62500)⟩, ⟨346, true, (65717/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 80, [10, 9, 3], ⟨128, true, (68769/200000)⟩⟩, ⟨.polynomial 81, [86, 10, 35], ⟨278, true, (43621/125000)⟩⟩, ⟨.polynomial 73, [84, 78, 16], ⟨349, true, (416457/1000000)⟩⟩, ⟨.polynomial 82, [46, 17, 70], ⟨469, true, (68693/200000)⟩⟩, ⟨.polynomial 74, [8, 46, 70], ⟨189, true, (24761/62500)⟩⟩, ⟨.polynomial 35, [31], ⟨134, false, (345081/500000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (216213/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 93, 102, 44, 29, 28, 82], ⟨478, true, (58717/500000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (58717/500000)⟩, ⟨135, false, (216213/250000)⟩, ⟨134, false, (345081/500000)⟩, ⟨189, true, (24761/62500)⟩, ⟨469, true, (68693/200000)⟩, ⟨349, true, (416457/1000000)⟩, ⟨278, true, (43621/125000)⟩, ⟨128, true, (68769/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 17, 101, 46, 25, 98, 28], ⟨146, true, (194877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 18, 102, 47, 15, 39, 1], ⟨467, true, (9581/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 56, 42, 106, 104, 38, 81], ⟨169, true, (10173/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 52, 104, 107, 47, 40, 15], ⟨167, true, (150031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 17, 24, 107, 106, 83, 7], ⟨179, true, (7823/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 53, 100, 102, 111, 30, 62], ⟨16, true, (99303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 10, 29, 103, 105, 95, 41], ⟨368, true, (62327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 29, 50, 45, 106, 96, 42], ⟨378, true, (208229/1000000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (208229/1000000)⟩, ⟨368, true, (62327/500000)⟩, ⟨16, true, (99303/1000000)⟩, ⟨179, true, (7823/62500)⟩, ⟨167, true, (150031/1000000)⟩, ⟨169, true, (10173/50000)⟩, ⟨467, true, (9581/62500)⟩, ⟨146, true, (194877/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 40, 31, 25, 47, 91, 90], ⟨456, true, (103753/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 83, 52, 15, 48, 92, 91], ⟨457, true, (62277/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 97, 25, 117, 20, 116], ⟨26, true, (63887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 44, 98, 65, 70, 73], ⟨456, false, (102289/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 92, 49, 67, 119, 53, 118], ⟨27, true, (208729/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [77, 10, 98, 100, 102, 41, 40], ⟨468, true, (118873/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [77, 88, 98, 6, 70, 38, 116], ⟨17, true, (99237/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [78, 89, 99, 7, 23, 107], ⟨279, true, (8603/62500)⟩⟩]
def state44 : List Endpoint := [⟨279, true, (8603/62500)⟩, ⟨17, true, (99237/1000000)⟩, ⟨468, true, (118873/1000000)⟩, ⟨27, true, (208729/1000000)⟩, ⟨456, false, (102289/250000)⟩, ⟨26, true, (63887/500000)⟩, ⟨457, true, (62277/500000)⟩, ⟨456, true, (103753/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨279, true, (8603/62500)⟩, ⟨17, true, (99237/1000000)⟩, ⟨468, true, (118873/1000000)⟩, ⟨27, true, (208729/1000000)⟩, ⟨456, false, (102289/250000)⟩, ⟨26, true, (63887/500000)⟩, ⟨457, true, (62277/500000)⟩, ⟨456, true, (103753/500000)⟩, ⟨378, true, (208229/1000000)⟩, ⟨368, true, (62327/500000)⟩, ⟨16, true, (99303/1000000)⟩, ⟨179, true, (7823/62500)⟩, ⟨167, true, (150031/1000000)⟩, ⟨169, true, (10173/50000)⟩, ⟨467, true, (9581/62500)⟩, ⟨135, false, (216213/250000)⟩, ⟨134, false, (345081/500000)⟩, ⟨349, true, (416457/1000000)⟩, ⟨128, true, (68769/200000)⟩, ⟨239, true, (65453/200000)⟩, ⟨34, true, (35519/100000)⟩, ⟨168, true, (28903/250000)⟩, ⟨178, true, (178143/1000000)⟩, ⟨578, true, (65657/500000)⟩, ⟨47, true, (7387/62500)⟩, ⟨69, true, (194583/1000000)⟩, ⟨479, true, (48963/500000)⟩, ⟨345, true, (33787/250000)⟩, ⟨248, true, (7933/50000)⟩, ⟨689, true, (337481/1000000)⟩, ⟨56, true, (41201/125000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 24, 25, 27, 28, 29, 30, 32, 38, 42, 45, 48, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 11, 26, 59, 2, 21, 29], ⟨678, true, (152169/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 23, 24, 59, 31, 11, 80], ⟨67, true, (36051/250000)⟩⟩, ⟨.polynomial 38, [5, 83, 74], ⟨25, true, (394729/1000000)⟩⟩, ⟨.polynomial 40, [85, 1, 67], ⟨37, true, (82551/250000)⟩⟩, ⟨.polynomial 42, [28, 85, 10], ⟨45, true, (167873/500000)⟩⟩, ⟨.polynomial 43, [86, 3, 61], ⟨56, true, (82551/250000)⟩⟩, ⟨.polynomial 46, [81, 79, 13], ⟨245, true, (196753/500000)⟩⟩, ⟨.polynomial 47, [82, 78, 21], ⟨247, true, (10603/31250)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (10603/31250)⟩, ⟨245, true, (196753/500000)⟩, ⟨56, true, (82551/250000)⟩, ⟨45, true, (167873/500000)⟩, ⟨37, true, (82551/250000)⟩, ⟨25, true, (394729/1000000)⟩, ⟨67, true, (36051/250000)⟩, ⟨678, true, (152169/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [73, 72, 20], ⟨137, true, (336031/1000000)⟩⟩, ⟨.polynomial 51, [74, 18, 30], ⟨138, true, (166633/500000)⟩⟩, ⟨.polynomial 52, [75, 73, 23], ⟨139, true, (19473/50000)⟩⟩, ⟨.polynomial 53, [19, 73, 63], ⟨389, true, (394229/1000000)⟩⟩, ⟨.polynomial 54, [18, 71, 70], ⟨145, true, (155277/500000)⟩⟩, ⟨.polynomial 55, [72, 39, 24], ⟨149, true, (158047/500000)⟩⟩, ⟨.polynomial 84, [28, 40, 67], ⟨469, true, (172111/500000)⟩⟩, ⟨.polynomial 76, [73, 71, 27], ⟨156, true, (336031/1000000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (336031/1000000)⟩, ⟨469, true, (172111/500000)⟩, ⟨149, true, (158047/500000)⟩, ⟨145, true, (155277/500000)⟩, ⟨389, true, (394229/1000000)⟩, ⟨139, true, (19473/50000)⟩, ⟨138, true, (166633/500000)⟩, ⟨137, true, (336031/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 85, [38, 27, 68], ⟨189, true, (396311/1000000)⟩⟩, ⟨.polynomial 56, [16, 70, 69], ⟨689, true, (338169/1000000)⟩⟩, ⟨.polynomial 57, [95, 92, 37, 46, 61], ⟨234, true, (33219/250000)⟩⟩, ⟨.polynomial 58, [46, 9, 86, 85, 35], ⟨358, true, (158777/1000000)⟩⟩, ⟨.polynomial 59, [40, 81, 15, 87, 57], ⟨48, true, (20999/100000)⟩⟩, ⟨.polynomial 60, [2, 82, 14, 88, 58], ⟨248, true, (79989/500000)⟩⟩, ⟨.polynomial 6, [91, 83, 89, 9, 59], ⟨148, true, (223373/1000000)⟩⟩, ⟨.polynomial 61, [90, 83, 40, 84, 60], ⟨489, true, (77417/500000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (77417/500000)⟩, ⟨148, true, (223373/1000000)⟩, ⟨248, true, (79989/500000)⟩, ⟨48, true, (20999/100000)⟩, ⟨358, true, (158777/1000000)⟩, ⟨234, true, (33219/250000)⟩, ⟨689, true, (338169/1000000)⟩, ⟨189, true, (396311/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [90, 85, 4, 11, 62], ⟨345, true, (33911/250000)⟩⟩, ⟨.polynomial 64, [5, 85, 56, 86, 62], ⟨589, true, (9153/62500)⟩⟩, ⟨.polynomial 8, [110, 12, 106, 102, 70], ⟨14, true, (124693/1000000)⟩⟩, ⟨.polynomial 86, [111, 10, 107, 45, 71], ⟨18, true, (124633/1000000)⟩⟩, ⟨.polynomial 87, [103, 83, 101, 13, 32], ⟨269, true, (17707/125000)⟩⟩, ⟨.polynomial 65, [103, 81, 29, 5, 72], ⟨479, true, (3061/31250)⟩⟩, ⟨.polynomial 77, [8, 55, 6, 35, 104, 109, 73], ⟨46, true, (131723/1000000)⟩⟩, ⟨.polynomial 66, [92, 27, 11, 55, 98, 112, 68], ⟨78, true, (47487/250000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (47487/250000)⟩, ⟨46, true, (131723/1000000)⟩, ⟨479, true, (3061/31250)⟩, ⟨269, true, (17707/125000)⟩, ⟨18, true, (124633/1000000)⟩, ⟨14, true, (124693/1000000)⟩, ⟨589, true, (9153/62500)⟩, ⟨345, true, (33911/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [14, 25, 6, 107, 87, 10, 77], ⟨568, true, (54571/250000)⟩⟩, ⟨.polynomial 78, [99, 38, 68, 111, 67, 106, 82], ⟨126, true, (7757/62500)⟩⟩, ⟨.polynomial 67, [95, 112, 14, 109, 101, 107, 71], ⟨268, true, (20957/200000)⟩⟩, ⟨.polynomial 68, [29, 24, 90, 69, 71, 100, 50], ⟨69, true, (98033/500000)⟩⟩, ⟨.polynomial 69, [14, 99, 12, 114, 110, 45, 79], ⟨346, true, (66051/500000)⟩⟩, ⟨.polynomial 22, [120, 96, 72, 105, 71, 43, 52], ⟨47, true, (118389/1000000)⟩⟩, ⟨.polynomial 70, [16, 92, 14, 110, 108, 44, 83], ⟨578, true, (132023/1000000)⟩⟩, ⟨.polynomial 71, [100, 30, 19, 98, 106, 97, 76], ⟨178, true, (178647/1000000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (178647/1000000)⟩, ⟨578, true, (132023/1000000)⟩, ⟨47, true, (118389/1000000)⟩, ⟨346, true, (66051/500000)⟩, ⟨69, true, (98033/500000)⟩, ⟨268, true, (20957/200000)⟩, ⟨126, true, (7757/62500)⟩, ⟨568, true, (54571/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨178, true, (178647/1000000)⟩, ⟨578, true, (132023/1000000)⟩, ⟨47, true, (118389/1000000)⟩, ⟨346, true, (66051/500000)⟩, ⟨69, true, (98033/500000)⟩, ⟨268, true, (20957/200000)⟩, ⟨126, true, (7757/62500)⟩, ⟨568, true, (54571/250000)⟩, ⟨78, true, (47487/250000)⟩, ⟨46, true, (131723/1000000)⟩, ⟨479, true, (3061/31250)⟩, ⟨269, true, (17707/125000)⟩, ⟨18, true, (124633/1000000)⟩, ⟨14, true, (124693/1000000)⟩, ⟨345, true, (33911/250000)⟩, ⟨489, true, (77417/500000)⟩, ⟨148, true, (223373/1000000)⟩, ⟨248, true, (79989/500000)⟩, ⟨48, true, (20999/100000)⟩, ⟨689, true, (338169/1000000)⟩, ⟨156, true, (336031/1000000)⟩, ⟨145, true, (155277/500000)⟩, ⟨389, true, (394229/1000000)⟩, ⟨139, true, (19473/50000)⟩, ⟨137, true, (336031/1000000)⟩, ⟨247, true, (10603/31250)⟩, ⟨245, true, (196753/500000)⟩, ⟨56, true, (82551/250000)⟩, ⟨25, true, (394729/1000000)⟩, ⟨678, true, (152169/1000000)⟩, ⟨279, true, (8603/62500)⟩, ⟨17, true, (99237/1000000)⟩, ⟨27, true, (208729/1000000)⟩, ⟨26, true, (63887/500000)⟩, ⟨456, true, (103753/500000)⟩, ⟨368, true, (62327/500000)⟩, ⟨179, true, (7823/62500)⟩, ⟨467, true, (9581/62500)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 24, 27, 28, 29, 31, 32, 33, 34, 37, 39, 40, 41, 43, 45, 47, 49, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [73, 86, 42, 35, 41, 7, 56], ⟨168, true, (23187/200000)⟩⟩, ⟨.polynomial 72, [34, 10, 83], ⟨24, true, (352497/1000000)⟩⟩, ⟨.polynomial 79, [91, 11, 5], ⟨34, true, (14273/40000)⟩⟩, ⟨.polynomial 28, [88, 14, 73], ⟨239, true, (40957/125000)⟩⟩, ⟨.polynomial 80, [10, 9, 3], ⟨128, true, (5388/15625)⟩⟩, ⟨.polynomial 81, [83, 10, 34], ⟨278, true, (174977/500000)⟩⟩, ⟨.polynomial 73, [81, 75, 16], ⟨349, true, (416483/1000000)⟩⟩, ⟨.polynomial 82, [44, 17, 67], ⟨469, true, (43031/125000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (43031/125000)⟩, ⟨349, true, (416483/1000000)⟩, ⟨278, true, (174977/500000)⟩, ⟨128, true, (5388/15625)⟩, ⟨239, true, (40957/125000)⟩, ⟨34, true, (14273/40000)⟩, ⟨24, true, (352497/1000000)⟩, ⟨168, true, (23187/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [8, 44, 67], ⟨189, true, (79363/200000)⟩⟩, ⟨.polynomial 35, [30], ⟨134, false, (344723/500000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (216089/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 90, 99, 43, 29, 28, 79], ⟨478, true, (23559/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 17, 98, 45, 25, 95, 28], ⟨146, true, (195027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 18, 99, 46, 15, 38, 1], ⟨467, true, (38423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 53, 41, 103, 101, 37, 78], ⟨169, true, (102343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 50, 101, 104, 46, 39, 15], ⟨167, true, (150327/1000000)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (150327/1000000)⟩, ⟨169, true, (102343/500000)⟩, ⟨467, true, (38423/250000)⟩, ⟨146, true, (195027/1000000)⟩, ⟨478, true, (23559/200000)⟩, ⟨135, false, (216089/250000)⟩, ⟨134, false, (344723/500000)⟩, ⟨189, true, (79363/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 17, 24, 104, 103, 80, 7], ⟨179, true, (31309/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 51, 97, 99, 108, 30, 59], ⟨16, true, (24827/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 10, 29, 100, 102, 92, 40], ⟨368, true, (124961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 29, 49, 44, 103, 93, 41], ⟨378, true, (209607/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 39, 31, 25, 46, 88, 87], ⟨456, true, (208941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 80, 51, 15, 47, 89, 88], ⟨457, true, (24977/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 94, 25, 114, 20, 113], ⟨26, true, (128003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 43, 95, 62, 67, 70], ⟨456, false, (408849/1000000)⟩⟩]
def state52 : List Endpoint := [⟨456, false, (408849/1000000)⟩, ⟨26, true, (128003/1000000)⟩, ⟨457, true, (24977/200000)⟩, ⟨456, true, (208941/1000000)⟩, ⟨378, true, (209607/1000000)⟩, ⟨368, true, (124961/1000000)⟩, ⟨16, true, (24827/250000)⟩, ⟨179, true, (31309/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 89, 48, 64, 116, 52, 115], ⟨27, true, (210301/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [74, 10, 95, 97, 99, 41, 40], ⟨468, true, (59453/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [74, 85, 95, 6, 67, 38, 113], ⟨17, true, (993/10000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 86, 96, 7, 23, 104], ⟨279, true, (137701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 11, 38, 94, 2, 27, 47], ⟨678, true, (152489/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 29, 30, 94, 56, 11, 115], ⟨67, true, (144479/1000000)⟩⟩, ⟨.polynomial 38, [5, 118, 109], ⟨25, true, (396301/1000000)⟩⟩, ⟨.polynomial 40, [120, 1, 102], ⟨37, true, (330479/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (330479/1000000)⟩, ⟨25, true, (396301/1000000)⟩, ⟨67, true, (144479/1000000)⟩, ⟨678, true, (152489/1000000)⟩, ⟨279, true, (137701/1000000)⟩, ⟨17, true, (993/10000)⟩, ⟨468, true, (59453/500000)⟩, ⟨27, true, (210301/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨37, true, (330479/1000000)⟩, ⟨25, true, (396301/1000000)⟩, ⟨67, true, (144479/1000000)⟩, ⟨678, true, (152489/1000000)⟩, ⟨279, true, (137701/1000000)⟩, ⟨17, true, (993/10000)⟩, ⟨27, true, (210301/1000000)⟩, ⟨456, false, (408849/1000000)⟩, ⟨26, true, (128003/1000000)⟩, ⟨457, true, (24977/200000)⟩, ⟨456, true, (208941/1000000)⟩, ⟨378, true, (209607/1000000)⟩, ⟨368, true, (124961/1000000)⟩, ⟨179, true, (31309/250000)⟩, ⟨167, true, (150327/1000000)⟩, ⟨169, true, (102343/500000)⟩, ⟨467, true, (38423/250000)⟩, ⟨135, false, (216089/250000)⟩, ⟨134, false, (344723/500000)⟩, ⟨349, true, (416483/1000000)⟩, ⟨128, true, (5388/15625)⟩, ⟨239, true, (40957/125000)⟩, ⟨34, true, (14273/40000)⟩, ⟨168, true, (23187/200000)⟩, ⟨178, true, (178647/1000000)⟩, ⟨47, true, (118389/1000000)⟩, ⟨69, true, (98033/500000)⟩, ⟨479, true, (3061/31250)⟩, ⟨345, true, (33911/250000)⟩, ⟨248, true, (79989/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 25, 27, 28, 29, 31, 32, 34, 36, 42, 46, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [25, 80, 9], ⟨45, true, (168137/500000)⟩⟩, ⟨.polynomial 43, [81, 3, 56], ⟨56, true, (330479/1000000)⟩⟩, ⟨.polynomial 46, [76, 74, 12], ⟨245, true, (394941/1000000)⟩⟩, ⟨.polynomial 47, [77, 73, 19], ⟨247, true, (84923/250000)⟩⟩, ⟨.polynomial 50, [68, 67, 18], ⟨137, true, (336327/1000000)⟩⟩, ⟨.polynomial 51, [69, 17, 28], ⟨138, true, (41737/125000)⟩⟩, ⟨.polynomial 52, [70, 68, 21], ⟨139, true, (195343/500000)⟩⟩, ⟨.polynomial 53, [18, 68, 58], ⟨389, true, (395607/1000000)⟩⟩]
def state54 : List Endpoint := [⟨389, true, (395607/1000000)⟩, ⟨139, true, (195343/500000)⟩, ⟨138, true, (41737/125000)⟩, ⟨137, true, (336327/1000000)⟩, ⟨247, true, (84923/250000)⟩, ⟨245, true, (394941/1000000)⟩, ⟨56, true, (330479/1000000)⟩, ⟨45, true, (168137/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [17, 66, 65], ⟨145, true, (62177/200000)⟩⟩, ⟨.polynomial 55, [67, 36, 22], ⟨149, true, (79047/250000)⟩⟩, ⟨.polynomial 84, [26, 37, 62], ⟨469, true, (86161/250000)⟩⟩, ⟨.polynomial 76, [68, 66, 25], ⟨156, true, (336327/1000000)⟩⟩, ⟨.polynomial 85, [36, 25, 63], ⟨189, true, (396883/1000000)⟩⟩, ⟨.polynomial 56, [16, 65, 64], ⟨689, true, (338489/1000000)⟩⟩, ⟨.polynomial 57, [90, 87, 35, 43, 56], ⟨234, true, (417/3125)⟩⟩, ⟨.polynomial 58, [43, 9, 81, 80, 33], ⟨358, true, (79653/500000)⟩⟩]
def state55 : List Endpoint := [⟨358, true, (79653/500000)⟩, ⟨234, true, (417/3125)⟩, ⟨689, true, (338489/1000000)⟩, ⟨189, true, (396883/1000000)⟩, ⟨156, true, (336327/1000000)⟩, ⟨469, true, (86161/250000)⟩, ⟨149, true, (79047/250000)⟩, ⟨145, true, (62177/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [38, 76, 15, 82, 52], ⟨48, true, (210647/1000000)⟩⟩, ⟨.polynomial 60, [2, 77, 14, 83, 53], ⟨248, true, (80293/500000)⟩⟩, ⟨.polynomial 6, [86, 78, 84, 9, 54], ⟨148, true, (111737/500000)⟩⟩, ⟨.polynomial 61, [85, 78, 38, 79, 55], ⟨489, true, (77421/500000)⟩⟩, ⟨.polynomial 63, [85, 80, 4, 11, 57], ⟨345, true, (135903/1000000)⟩⟩, ⟨.polynomial 64, [5, 80, 51, 81, 57], ⟨589, true, (146609/1000000)⟩⟩, ⟨.polynomial 8, [105, 12, 101, 97, 65], ⟨14, true, (124709/1000000)⟩⟩, ⟨.polynomial 86, [106, 10, 102, 43, 66], ⟨18, true, (3903/31250)⟩⟩]
def state56 : List Endpoint := [⟨18, true, (3903/31250)⟩, ⟨14, true, (124709/1000000)⟩, ⟨589, true, (146609/1000000)⟩, ⟨345, true, (135903/1000000)⟩, ⟨489, true, (77421/500000)⟩, ⟨148, true, (111737/500000)⟩, ⟨248, true, (80293/500000)⟩, ⟨48, true, (210647/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 87, [98, 78, 96, 13, 31], ⟨269, true, (70929/500000)⟩⟩, ⟨.polynomial 65, [98, 76, 29, 5, 67], ⟨479, true, (48981/500000)⟩⟩, ⟨.polynomial 77, [8, 52, 6, 34, 99, 104, 68], ⟨46, true, (132171/1000000)⟩⟩, ⟨.polynomial 66, [87, 27, 11, 52, 93, 107, 63], ⟨78, true, (95169/500000)⟩⟩, ⟨.polynomial 16, [14, 25, 6, 102, 82, 10, 72], ⟨568, true, (27399/125000)⟩⟩, ⟨.polynomial 78, [94, 37, 63, 106, 62, 101, 77], ⟨126, true, (124293/1000000)⟩⟩, ⟨.polynomial 67, [90, 107, 14, 104, 96, 102, 66], ⟨268, true, (20989/200000)⟩⟩, ⟨.polynomial 68, [29, 24, 85, 64, 66, 95, 48], ⟨69, true, (196771/1000000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (196771/1000000)⟩, ⟨268, true, (20989/200000)⟩, ⟨126, true, (124293/1000000)⟩, ⟨568, true, (27399/125000)⟩, ⟨78, true, (95169/500000)⟩, ⟨46, true, (132171/1000000)⟩, ⟨479, true, (48981/500000)⟩, ⟨269, true, (70929/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [14, 94, 12, 109, 105, 44, 74], ⟨346, true, (132411/1000000)⟩⟩, ⟨.polynomial 22, [115, 91, 67, 100, 66, 42, 50], ⟨47, true, (118499/1000000)⟩⟩, ⟨.polynomial 70, [16, 87, 14, 105, 103, 43, 78], ⟨578, true, (132351/1000000)⟩⟩, ⟨.polynomial 71, [95, 30, 19, 93, 101, 92, 71], ⟨178, true, (89449/500000)⟩⟩, ⟨.polynomial 24, [101, 114, 70, 48, 69, 7, 84], ⟨168, true, (23217/200000)⟩⟩, ⟨.polynomial 72, [45, 10, 111], ⟨24, true, (176587/500000)⟩⟩, ⟨.polynomial 79, [119, 11, 5], ⟨34, true, (178791/500000)⟩⟩, ⟨.polynomial 28, [116, 14, 101], ⟨239, true, (163929/500000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (163929/500000)⟩, ⟨34, true, (178791/500000)⟩, ⟨24, true, (176587/500000)⟩, ⟨168, true, (23217/200000)⟩, ⟨178, true, (89449/500000)⟩, ⟨578, true, (132351/1000000)⟩, ⟨47, true, (118499/1000000)⟩, ⟨346, true, (132411/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 80, [10, 9, 3], ⟨128, true, (345323/1000000)⟩⟩, ⟨.polynomial 81, [111, 10, 44], ⟨278, true, (175217/500000)⟩⟩, ⟨.polynomial 73, [109, 103, 16], ⟨349, true, (416493/1000000)⟩⟩, ⟨.polynomial 82, [59, 17, 95], ⟨469, true, (172327/500000)⟩⟩, ⟨.polynomial 74, [8, 57, 95], ⟨189, true, (198567/500000)⟩⟩, ⟨.polynomial 35, [36], ⟨134, false, (137823/200000)⟩⟩, ⟨.polynomial 36, [25], ⟨135, false, (864097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [97, 118, 127, 53, 30, 29, 107], ⟨478, true, (58983/500000)⟩⟩]
def state59 : List Endpoint := [⟨478, true, (58983/500000)⟩, ⟨135, false, (864097/1000000)⟩, ⟨134, false, (137823/200000)⟩, ⟨189, true, (198567/500000)⟩, ⟨469, true, (172327/500000)⟩, ⟨349, true, (416493/1000000)⟩, ⟨278, true, (175217/500000)⟩, ⟨128, true, (345323/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨478, true, (58983/500000)⟩, ⟨135, false, (864097/1000000)⟩, ⟨134, false, (137823/200000)⟩, ⟨189, true, (198567/500000)⟩, ⟨469, true, (172327/500000)⟩, ⟨349, true, (416493/1000000)⟩, ⟨278, true, (175217/500000)⟩, ⟨128, true, (345323/1000000)⟩, ⟨239, true, (163929/500000)⟩, ⟨34, true, (178791/500000)⟩, ⟨24, true, (176587/500000)⟩, ⟨168, true, (23217/200000)⟩, ⟨178, true, (89449/500000)⟩, ⟨578, true, (132351/1000000)⟩, ⟨47, true, (118499/1000000)⟩, ⟨346, true, (132411/1000000)⟩, ⟨69, true, (196771/1000000)⟩, ⟨268, true, (20989/200000)⟩, ⟨78, true, (95169/500000)⟩, ⟨479, true, (48981/500000)⟩, ⟨269, true, (70929/500000)⟩, ⟨18, true, (3903/31250)⟩, ⟨14, true, (124709/1000000)⟩, ⟨345, true, (135903/1000000)⟩, ⟨489, true, (77421/500000)⟩, ⟨148, true, (111737/500000)⟩, ⟨248, true, (80293/500000)⟩, ⟨689, true, (338489/1000000)⟩, ⟨156, true, (336327/1000000)⟩, ⟨389, true, (395607/1000000)⟩, ⟨139, true, (195343/500000)⟩, ⟨137, true, (336327/1000000)⟩, ⟨247, true, (84923/250000)⟩, ⟨245, true, (394941/1000000)⟩, ⟨56, true, (330479/1000000)⟩, ⟨25, true, (396301/1000000)⟩, ⟨279, true, (137701/1000000)⟩, ⟨17, true, (993/10000)⟩, ⟨26, true, (128003/1000000)⟩, ⟨456, true, (208941/1000000)⟩, ⟨368, true, (124961/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 27, 28, 29, 30, 34, 36, 40, 41, 43, 44, 45, 46, 49, 52, 53, 56, 58, 60, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 17, 88, 38, 22, 85, 25], ⟨146, true, (97549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 18, 89, 39, 15, 33, 1], ⟨467, true, (4809/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 44, 36, 93, 91, 32, 68], ⟨169, true, (205241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 43, 91, 94, 40, 34, 15], ⟨167, true, (75229/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 17, 22, 94, 93, 70, 7], ⟨179, true, (125269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 44, 87, 89, 98, 27, 50], ⟨16, true, (9931/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 10, 26, 90, 92, 82, 35], ⟨368, true, (125107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 26, 43, 39, 93, 83, 36], ⟨378, true, (210277/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (210277/1000000)⟩, ⟨368, true, (125107/1000000)⟩, ⟨16, true, (9931/100000)⟩, ⟨179, true, (125269/1000000)⟩, ⟨167, true, (75229/500000)⟩, ⟨169, true, (205241/1000000)⟩, ⟨467, true, (4809/31250)⟩, ⟨146, true, (97549/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [60, 35, 28, 25, 41, 78, 77], ⟨456, true, (41921/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [61, 70, 45, 15, 42, 79, 78], ⟨457, true, (125037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 84, 25, 104, 20, 103], ⟨26, true, (128111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 39, 85, 53, 57, 60], ⟨456, false, (408707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 79, 43, 55, 106, 47, 105], ⟨27, true, (211051/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [64, 10, 85, 87, 89, 38, 37], ⟨468, true, (2973/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 75, 85, 6, 58, 35, 103], ⟨17, true, (19867/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 76, 86, 7, 23, 94], ⟨279, true, (2152/15625)⟩⟩]
def state61 : List Endpoint := [⟨279, true, (2152/15625)⟩, ⟨17, true, (19867/200000)⟩, ⟨468, true, (2973/25000)⟩, ⟨27, true, (211051/1000000)⟩, ⟨456, false, (408707/1000000)⟩, ⟨26, true, (128111/1000000)⟩, ⟨457, true, (125037/1000000)⟩, ⟨456, true, (41921/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [64, 11, 35, 84, 2, 27, 43], ⟨678, true, (152637/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 29, 30, 84, 51, 11, 105], ⟨67, true, (36153/250000)⟩⟩, ⟨.polynomial 38, [5, 108, 99], ⟨25, true, (397051/1000000)⟩⟩, ⟨.polynomial 40, [110, 1, 92], ⟨37, true, (82653/250000)⟩⟩, ⟨.polynomial 42, [34, 110, 10], ⟨45, true, (42067/125000)⟩⟩, ⟨.polynomial 43, [111, 3, 86], ⟨56, true, (82653/250000)⟩⟩, ⟨.polynomial 46, [106, 104, 13], ⟨245, true, (79121/200000)⟩⟩, ⟨.polynomial 47, [107, 103, 21], ⟨247, true, (21243/62500)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (21243/62500)⟩, ⟨245, true, (79121/200000)⟩, ⟨56, true, (82653/250000)⟩, ⟨45, true, (42067/125000)⟩, ⟨37, true, (82653/250000)⟩, ⟨25, true, (397051/1000000)⟩, ⟨67, true, (36153/250000)⟩, ⟨678, true, (152637/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨247, true, (21243/62500)⟩, ⟨245, true, (79121/200000)⟩, ⟨56, true, (82653/250000)⟩, ⟨45, true, (42067/125000)⟩, ⟨37, true, (82653/250000)⟩, ⟨25, true, (397051/1000000)⟩, ⟨678, true, (152637/1000000)⟩, ⟨279, true, (2152/15625)⟩, ⟨17, true, (19867/200000)⟩, ⟨27, true, (211051/1000000)⟩, ⟨456, false, (408707/1000000)⟩, ⟨26, true, (128111/1000000)⟩, ⟨457, true, (125037/1000000)⟩, ⟨456, true, (41921/200000)⟩, ⟨378, true, (210277/1000000)⟩, ⟨368, true, (125107/1000000)⟩, ⟨179, true, (125269/1000000)⟩, ⟨167, true, (75229/500000)⟩, ⟨467, true, (4809/31250)⟩, ⟨135, false, (864097/1000000)⟩, ⟨134, false, (137823/200000)⟩, ⟨349, true, (416493/1000000)⟩, ⟨128, true, (345323/1000000)⟩, ⟨239, true, (163929/500000)⟩, ⟨34, true, (178791/500000)⟩, ⟨168, true, (23217/200000)⟩, ⟨178, true, (89449/500000)⟩, ⟨47, true, (118499/1000000)⟩, ⟨69, true, (196771/1000000)⟩, ⟨479, true, (48981/500000)⟩, ⟨345, true, (135903/1000000)⟩, ⟨248, true, (80293/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (34656457/62750000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 25, 26, 29, 31, 32, 33, 35, 36, 38, 40, 43, 47, 50, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 50, [63, 62, 17], ⟨137, true, (168229/500000)⟩⟩, ⟨.polynomial 51, [64, 16, 26], ⟨138, true, (20887/62500)⟩⟩, ⟨.polynomial 53, [16, 62, 52], ⟨389, true, (396277/1000000)⟩⟩, ⟨.polynomial 54, [15, 60, 59], ⟨145, true, (311037/1000000)⟩⟩, ⟨.polynomial 55, [61, 33, 20], ⟨149, true, (316231/1000000)⟩⟩, ⟨.polynomial 84, [23, 34, 56], ⟨469, true, (6897/20000)⟩⟩, ⟨.polynomial 76, [62, 60, 23], ⟨156, true, (168229/500000)⟩⟩, ⟨.polynomial 85, [33, 23, 57], ⟨189, true, (397167/1000000)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (397167/1000000)⟩, ⟨156, true, (168229/500000)⟩, ⟨469, true, (6897/20000)⟩, ⟨149, true, (316231/1000000)⟩, ⟨145, true, (311037/1000000)⟩, ⟨389, true, (396277/1000000)⟩, ⟨138, true, (20887/62500)⟩, ⟨137, true, (168229/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 56, [14, 59, 58], ⟨689, true, (338637/1000000)⟩⟩, ⟨.polynomial 57, [84, 81, 32, 40, 50], ⟨234, true, (16713/125000)⟩⟩, ⟨.polynomial 58, [40, 8, 75, 74, 30], ⟨358, true, (79783/500000)⟩⟩, ⟨.polynomial 59, [35, 70, 14, 76, 48], ⟨48, true, (210957/1000000)⟩⟩, ⟨.polynomial 60, [2, 71, 13, 77, 49], ⟨248, true, (40217/250000)⟩⟩, ⟨.polynomial 6, [80, 72, 78, 9, 50], ⟨148, true, (1397/6250)⟩⟩, ⟨.polynomial 61, [79, 72, 35, 73, 51], ⟨489, true, (30969/200000)⟩⟩, ⟨.polynomial 63, [79, 74, 4, 11, 53], ⟨345, true, (34007/250000)⟩⟩]
def state64 : List Endpoint := [⟨345, true, (34007/250000)⟩, ⟨489, true, (30969/200000)⟩, ⟨148, true, (1397/6250)⟩, ⟨248, true, (40217/250000)⟩, ⟨48, true, (210957/1000000)⟩, ⟨358, true, (79783/500000)⟩, ⟨234, true, (16713/125000)⟩, ⟨689, true, (338637/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 64, [5, 74, 48, 75, 53], ⟨589, true, (2292/15625)⟩⟩, ⟨.polynomial 8, [99, 12, 95, 91, 59], ⟨14, true, (31179/250000)⟩⟩, ⟨.polynomial 86, [100, 10, 96, 40, 60], ⟨18, true, (62513/500000)⟩⟩, ⟨.polynomial 87, [92, 72, 90, 13, 29], ⟨269, true, (28391/200000)⟩⟩, ⟨.polynomial 65, [92, 70, 27, 5, 61], ⟨479, true, (6123/62500)⟩⟩, ⟨.polynomial 77, [8, 49, 6, 32, 93, 98, 62], ⟨46, true, (132383/1000000)⟩⟩, ⟨.polynomial 66, [81, 26, 11, 49, 87, 101, 59], ⟨78, true, (190537/1000000)⟩⟩, ⟨.polynomial 16, [14, 24, 6, 96, 76, 10, 66], ⟨568, true, (109807/500000)⟩⟩]
def state65 : List Endpoint := [⟨568, true, (109807/500000)⟩, ⟨78, true, (190537/1000000)⟩, ⟨46, true, (132383/1000000)⟩, ⟨479, true, (6123/62500)⟩, ⟨269, true, (28391/200000)⟩, ⟨18, true, (62513/500000)⟩, ⟨14, true, (31179/250000)⟩, ⟨589, true, (2292/15625)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 67, [83, 100, 13, 97, 89, 95, 61], ⟨268, true, (1641/15625)⟩⟩, ⟨.polynomial 69, [12, 86, 10, 101, 97, 40, 66], ⟨346, true, (132557/1000000)⟩⟩, ⟨.polynomial 22, [107, 83, 62, 92, 61, 38, 45], ⟨47, true, (118553/1000000)⟩⟩, ⟨.polynomial 70, [14, 79, 12, 97, 95, 39, 70], ⟨578, true, (132501/1000000)⟩⟩, ⟨.polynomial 71, [87, 27, 17, 85, 93, 84, 65], ⟨178, true, (179017/1000000)⟩⟩, ⟨.polynomial 24, [93, 106, 65, 44, 64, 5, 76], ⟨168, true, (23231/200000)⟩⟩, ⟨.polynomial 72, [41, 8, 103], ⟨24, true, (176747/500000)⟩⟩, ⟨.polynomial 79, [111, 9, 5], ⟨34, true, (17897/50000)⟩⟩]
def state66 : List Endpoint := [⟨34, true, (17897/50000)⟩, ⟨24, true, (176747/500000)⟩, ⟨168, true, (23231/200000)⟩, ⟨178, true, (179017/1000000)⟩, ⟨578, true, (132501/1000000)⟩, ⟨47, true, (118553/1000000)⟩, ⟨346, true, (132557/1000000)⟩, ⟨268, true, (1641/15625)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨34, true, (17897/50000)⟩, ⟨24, true, (176747/500000)⟩, ⟨168, true, (23231/200000)⟩, ⟨178, true, (179017/1000000)⟩, ⟨578, true, (132501/1000000)⟩, ⟨47, true, (118553/1000000)⟩, ⟨346, true, (132557/1000000)⟩, ⟨268, true, (1641/15625)⟩, ⟨78, true, (190537/1000000)⟩, ⟨479, true, (6123/62500)⟩, ⟨269, true, (28391/200000)⟩, ⟨18, true, (62513/500000)⟩, ⟨14, true, (31179/250000)⟩, ⟨345, true, (34007/250000)⟩, ⟨148, true, (1397/6250)⟩, ⟨248, true, (40217/250000)⟩, ⟨48, true, (210957/1000000)⟩, ⟨689, true, (338637/1000000)⟩, ⟨156, true, (168229/500000)⟩, ⟨145, true, (311037/1000000)⟩, ⟨389, true, (396277/1000000)⟩, ⟨137, true, (168229/500000)⟩, ⟨247, true, (21243/62500)⟩, ⟨245, true, (79121/200000)⟩, ⟨56, true, (82653/250000)⟩, ⟨25, true, (397051/1000000)⟩, ⟨678, true, (152637/1000000)⟩, ⟨279, true, (2152/15625)⟩, ⟨17, true, (19867/200000)⟩, ⟨27, true, (211051/1000000)⟩, ⟨26, true, (128111/1000000)⟩, ⟨456, true, (41921/200000)⟩, ⟨368, true, (125107/1000000)⟩, ⟨179, true, (125269/1000000)⟩, ⟨467, true, (4809/31250)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 18, 19, 20, 23, 25, 28, 29, 31, 32, 33, 34, 37, 38, 39, 40, 41, 43, 45, 47, 48, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 28, [75, 10, 61], ⟨239, true, (65591/200000)⟩⟩, ⟨.polynomial 81, [69, 8, 27], ⟨278, true, (350661/1000000)⟩⟩, ⟨.polynomial 73, [68, 62, 11], ⟨349, true, (416499/1000000)⟩⟩, ⟨.polynomial 82, [37, 12, 54], ⟨469, true, (43107/125000)⟩⟩, ⟨.polynomial 74, [7, 37, 54], ⟨189, true, (198643/500000)⟩⟩, ⟨.polynomial 35, [24], ⟨134, false, (688963/1000000)⟩⟩, ⟨.polynomial 36, [19], ⟨135, false, (215993/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 76, 85, 36, 23, 22, 66], ⟨478, true, (23609/200000)⟩⟩]
def state67 : List Endpoint := [⟨478, true, (23609/200000)⟩, ⟨135, false, (215993/250000)⟩, ⟨134, false, (688963/1000000)⟩, ⟨189, true, (198643/500000)⟩, ⟨469, true, (43107/125000)⟩, ⟨349, true, (416499/1000000)⟩, ⟨278, true, (350661/1000000)⟩, ⟨239, true, (65591/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [56, 15, 84, 38, 20, 81, 22], ⟨146, true, (48783/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 16, 85, 39, 14, 31, 1], ⟨467, true, (76991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 42, 86, 89, 38, 31, 13], ⟨167, true, (75261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 15, 19, 89, 88, 66, 6], ⟨179, true, (62643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 43, 82, 84, 93, 24, 50], ⟨16, true, (99311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 9, 23, 85, 87, 78, 33], ⟨368, true, (125179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 23, 41, 36, 88, 79, 34], ⟨378, true, (42121/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 32, 25, 22, 38, 74, 73], ⟨456, true, (26239/125000)⟩⟩]
def state68 : List Endpoint := [⟨456, true, (26239/125000)⟩, ⟨378, true, (42121/200000)⟩, ⟨368, true, (125179/1000000)⟩, ⟨16, true, (99311/1000000)⟩, ⟨179, true, (62643/500000)⟩, ⟨167, true, (75261/500000)⟩, ⟨467, true, (76991/500000)⟩, ⟨146, true, (48783/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 66, 43, 14, 39, 75, 74], ⟨457, true, (125107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 80, 23, 99, 18, 98], ⟨26, true, (64081/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 36, 81, 53, 57, 59], ⟨456, false, (204321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 75, 40, 55, 101, 44, 100], ⟨27, true, (211407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 70, 80, 5, 57, 31, 97], ⟨17, true, (99353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 71, 81, 6, 20, 88], ⟨279, true, (137741/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 25, 26, 78, 46, 9, 98], ⟨67, true, (5787/40000)⟩⟩, ⟨.polynomial 40, [102, 0, 85], ⟨37, true, (13227/40000)⟩⟩]
def state69 : List Endpoint := [⟨37, true, (13227/40000)⟩, ⟨67, true, (5787/40000)⟩, ⟨279, true, (137741/1000000)⟩, ⟨17, true, (99353/1000000)⟩, ⟨27, true, (211407/1000000)⟩, ⟨456, false, (204321/500000)⟩, ⟨26, true, (64081/500000)⟩, ⟨457, true, (125107/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨37, true, (13227/40000)⟩, ⟨279, true, (137741/1000000)⟩, ⟨17, true, (99353/1000000)⟩, ⟨27, true, (211407/1000000)⟩, ⟨456, false, (204321/500000)⟩, ⟨26, true, (64081/500000)⟩, ⟨457, true, (125107/1000000)⟩, ⟨456, true, (26239/125000)⟩, ⟨378, true, (42121/200000)⟩, ⟨368, true, (125179/1000000)⟩, ⟨179, true, (62643/500000)⟩, ⟨167, true, (75261/500000)⟩, ⟨467, true, (76991/500000)⟩, ⟨135, false, (215993/250000)⟩, ⟨134, false, (688963/1000000)⟩, ⟨349, true, (416499/1000000)⟩, ⟨239, true, (65591/200000)⟩, ⟨34, true, (17897/50000)⟩, ⟨168, true, (23231/200000)⟩, ⟨47, true, (118553/1000000)⟩, ⟨479, true, (6123/62500)⟩, ⟨345, true, (34007/250000)⟩, ⟨248, true, (40217/250000)⟩, ⟨356, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1245386565983/5522000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 21, 23, 24, 26, 29, 33, 37, 39, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 42, [19, 63, 6], ⟨45, true, (16833/50000)⟩⟩, ⟨.polynomial 46, [59, 57, 8], ⟨245, true, (49489/125000)⟩⟩, ⟨.polynomial 47, [60, 56, 14], ⟨247, true, (169991/500000)⟩⟩, ⟨.polynomial 50, [52, 51, 14], ⟨137, true, (168261/500000)⟩⟩, ⟨.polynomial 51, [53, 13, 22], ⟨138, true, (167167/500000)⟩⟩, ⟨.polynomial 53, [13, 51, 41], ⟨389, true, (79321/200000)⟩⟩, ⟨.polynomial 54, [12, 49, 48], ⟨145, true, (311107/1000000)⟩⟩, ⟨.polynomial 84, [19, 27, 44], ⟨469, true, (6899/20000)⟩⟩]
def state70 : List Endpoint := [⟨469, true, (6899/20000)⟩, ⟨145, true, (311107/1000000)⟩, ⟨389, true, (79321/200000)⟩, ⟨138, true, (167167/500000)⟩, ⟨137, true, (168261/500000)⟩, ⟨247, true, (169991/500000)⟩, ⟨245, true, (49489/125000)⟩, ⟨45, true, (16833/50000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 76, [50, 48, 19], ⟨156, true, (168261/500000)⟩⟩, ⟨.polynomial 57, [68, 66, 25, 31, 39], ⟨234, true, (33457/250000)⟩⟩, ⟨.polynomial 58, [31, 5, 61, 60, 24], ⟨358, true, (15969/100000)⟩⟩, ⟨.polynomial 59, [28, 56, 10, 62, 37], ⟨48, true, (211103/1000000)⟩⟩, ⟨.polynomial 60, [2, 57, 10, 63, 38], ⟨248, true, (160999/1000000)⟩⟩, ⟨.polynomial 61, [64, 57, 28, 58, 39], ⟨489, true, (154847/1000000)⟩⟩, ⟨.polynomial 63, [64, 59, 3, 7, 41], ⟨345, true, (136087/1000000)⟩⟩, ⟨.polynomial 87, [73, 54, 71, 7, 19], ⟨269, true, (71/500)⟩⟩]
def state71 : List Endpoint := [⟨269, true, (71/500)⟩, ⟨345, true, (136087/1000000)⟩, ⟨489, true, (154847/1000000)⟩, ⟨248, true, (160999/1000000)⟩, ⟨48, true, (211103/1000000)⟩, ⟨358, true, (15969/100000)⟩, ⟨234, true, (33457/250000)⟩, ⟨156, true, (168261/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 65, [73, 52, 17, 2, 46], ⟨479, true, (9797/100000)⟩⟩, ⟨.polynomial 66, [62, 17, 6, 36, 68, 80, 43], ⟨78, true, (23829/125000)⟩⟩, ⟨.polynomial 67, [63, 78, 7, 76, 69, 74, 44], ⟨268, true, (52531/500000)⟩⟩, ⟨.polynomial 22, [84, 62, 44, 71, 43, 25, 32], ⟨47, true, (118579/1000000)⟩⟩, ⟨.polynomial 70, [7, 58, 6, 75, 73, 26, 51], ⟨578, true, (132571/1000000)⟩⟩, ⟨.polynomial 71, [66, 17, 10, 64, 72, 63, 47], ⟨178, true, (89537/500000)⟩⟩, ⟨.polynomial 28, [82, 6, 69], ⟨239, true, (41/125)⟩⟩, ⟨.polynomial 73, [75, 69, 6], ⟨349, true, (416501/1000000)⟩⟩]
def state72 : List Endpoint := [⟨349, true, (416501/1000000)⟩, ⟨239, true, (41/125)⟩, ⟨178, true, (89537/500000)⟩, ⟨578, true, (132571/1000000)⟩, ⟨47, true, (118579/1000000)⟩, ⟨268, true, (52531/500000)⟩, ⟨78, true, (23829/125000)⟩, ⟨479, true, (9797/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨349, true, (416501/1000000)⟩, ⟨239, true, (41/125)⟩, ⟨178, true, (89537/500000)⟩, ⟨578, true, (132571/1000000)⟩, ⟨47, true, (118579/1000000)⟩, ⟨268, true, (52531/500000)⟩, ⟨78, true, (23829/125000)⟩, ⟨479, true, (9797/100000)⟩, ⟨345, true, (136087/1000000)⟩, ⟨248, true, (160999/1000000)⟩, ⟨48, true, (211103/1000000)⟩, ⟨156, true, (168261/500000)⟩, ⟨389, true, (79321/200000)⟩, ⟨137, true, (168261/500000)⟩, ⟨247, true, (169991/500000)⟩, ⟨279, true, (137741/1000000)⟩, ⟨17, true, (99353/1000000)⟩, ⟨27, true, (211407/1000000)⟩, ⟨26, true, (64081/500000)⟩, ⟨368, true, (125179/1000000)⟩, ⟨179, true, (62643/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 18, 20, 21, 25, 26, 27, 29, 33, 34, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 74, [2, 20, 31], ⟨189, true, (4967/12500)⟩⟩, ⟨.polynomial 36, [9], ⟨135, false, (863913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [32, 49, 57, 19, 12, 11, 41], ⟨478, true, (118083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [32, 8, 56, 21, 7, 17, 0], ⟨467, true, (154027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [32, 23, 57, 60, 20, 17, 6], ⟨167, true, (75277/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [32, 8, 11, 60, 59, 40, 4], ⟨179, true, (125293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [32, 13, 21, 20, 57, 50, 18], ⟨378, true, (52691/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [5, 18, 50, 28, 29, 30], ⟨456, false, (40861/100000)⟩⟩]
def state73 : List Endpoint := [⟨456, false, (40861/100000)⟩, ⟨378, true, (52691/250000)⟩, ⟨179, true, (125293/1000000)⟩, ⟨167, true, (75277/500000)⟩, ⟨467, true, (154027/1000000)⟩, ⟨478, true, (118083/1000000)⟩, ⟨135, false, (863913/1000000)⟩, ⟨189, true, (4967/12500)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [32, 39, 48, 1, 9, 53], ⟨279, true, (137747/1000000)⟩⟩, ⟨.polynomial 47, [59, 55, 5], ⟨247, true, (340027/1000000)⟩⟩, ⟨.polynomial 48, [57, 1, 43], ⟨259, true, (323747/1000000)⟩⟩, ⟨.polynomial 50, [54, 53, 6], ⟨137, true, (168277/500000)⟩⟩, ⟨.polynomial 53, [5, 52, 43], ⟨389, true, (99191/250000)⟩⟩, ⟨.polynomial 84, [9, 20, 45], ⟨469, true, (344997/1000000)⟩⟩, ⟨.polynomial 61, [58, 52, 14, 53, 36], ⟨489, true, (4839/31250)⟩⟩, ⟨.polynomial 87, [65, 49, 63, 1, 7], ⟨269, true, (71011/500000)⟩⟩]
def state74 : List Endpoint := [⟨269, true, (71011/500000)⟩, ⟨489, true, (4839/31250)⟩, ⟨469, true, (344997/1000000)⟩, ⟨389, true, (99191/250000)⟩, ⟨137, true, (168277/500000)⟩, ⟨259, true, (323747/1000000)⟩, ⟨247, true, (340027/1000000)⟩, ⟨279, true, (137747/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨269, true, (71011/500000)⟩, ⟨489, true, (4839/31250)⟩, ⟨389, true, (99191/250000)⟩, ⟨137, true, (168277/500000)⟩, ⟨259, true, (323747/1000000)⟩, ⟨247, true, (340027/1000000)⟩, ⟨279, true, (137747/1000000)⟩, ⟨179, true, (125293/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 3, 4, 5, 6, 7, 10, 38, 40, 41, 42, 47, 52, 53, 56, 57, 58, 60, 61, 65, 67, 68, 69, 70, 73, 74] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 65, [20, 12, 6, 1, 10], ⟨479, true, (97971/1000000)⟩⟩, ⟨.polynomial 28, [23, 1, 17], ⟨239, true, (164011/500000)⟩⟩, ⟨.polynomial 88, [16, 1, 9], ⟨149, true, (39533/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [14, 2, 9, 8, 24, 21, 5], ⟨378, true, (105421/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [13, 16, 19, 0, 2, 23], ⟨279, true, (551/4000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (551/4000)⟩, ⟨378, true, (105421/500000)⟩, ⟨149, true, (39533/125000)⟩, ⟨239, true, (164011/500000)⟩, ⟨479, true, (97971/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-164011/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-323747/1000000),[])]
def factor2 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-168277/500000),[])]
def factor3 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-71011/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-551/4000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-39533/125000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor15 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor16 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor21 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (164011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((164011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (323747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((323747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (168277/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((168277/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (71011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((71011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (551/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((551/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (39533/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((39533/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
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
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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

def terminalBox : Box := [((124011/1000000),(287399/500000)), ((125123/1000000),(34189/62500)), ((7079/15625),(874877/1000000)), ((212601/500000),(867279/1000000)), ((449287/1000000),(874877/1000000)), ((2657/6250),(867279/1000000)), ((16691/62500),(142137/200000)), ((124011/1000000),(482379/1000000)), ((4106/15625),(198269/400000)), ((568631/1000000),(85243/100000)), ((409517/500000),1), ((124011/1000000),(31657/55000)), ((125123/1000000),(20647/50000)), ((793173/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(548473/1000000)), ((451527/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((265527/1000000),(712731/1000000)), ((31/251),(241291/500000)), ((52251/200000),(198269/400000)), ((568379/1000000),(171019/200000)), ((163501/200000),1), ((31/251),(31657/55000)), ((31/251),(138187/250000)), ((79179/100000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(548473/1000000)⟩, ⟨0,2,true,(451527/1000000)⟩, ⟨1,12,false,(138187/250000)⟩, ⟨2,9,true,(568379/1000000)⟩, ⟨3,9,false,(171019/200000)⟩, ⟨4,6,false,(712731/1000000)⟩, ⟨5,6,true,(265527/1000000)⟩, ⟨6,8,true,(52251/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((62477/500000),(548473/1000000)), ((451527/1000000),(437523/500000)), ((23343/55000),(867777/1000000)), ((446507/1000000),(437523/500000)), ((23343/55000),(867777/1000000)), ((265527/1000000),(712731/1000000)), ((31/251),(241291/500000)), ((52251/200000),(198269/400000)), ((568379/1000000),(171019/200000)), ((163501/200000),1), ((31/251),(31657/55000)), ((62477/500000),(207553/500000)), ((79179/100000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(8374/15625)⟩, ⟨7,12,false,(207553/500000)⟩, ⟨8,5,false,(867777/1000000)⟩, ⟨9,3,false,(867777/1000000)⟩, ⟨10,2,false,(437523/500000)⟩, ⟨11,4,false,(437523/500000)⟩, ⟨12,12,true,(62477/500000)⟩, ⟨13,1,true,(62477/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7749/62500),(3593/6250)), ((62517/500000),(34189/62500)), ((7079/15625),(437523/500000)), ((2657/6250),(867777/1000000)), ((446507/1000000),(437523/500000)), ((23343/55000),(867777/1000000)), ((265527/1000000),(712731/1000000)), ((31/251),(241291/500000)), ((52251/200000),(198269/400000)), ((568379/1000000),(171019/200000)), ((163501/200000),1), ((61999/500000),(31657/55000)), ((62517/500000),(207553/500000)), ((79179/100000),1)]
def cutGroup2 : List Cut := [⟨14,3,true,(2657/6250)⟩, ⟨15,0,false,(3593/6250)⟩, ⟨16,0,true,(7749/62500)⟩, ⟨17,1,true,(62517/500000)⟩, ⟨18,12,true,(62517/500000)⟩, ⟨19,11,true,(61999/500000)⟩, ⟨0,1,false,(34189/62500)⟩, ⟨0,2,true,(7079/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7749/62500),(3593/6250)), ((62517/500000),(34189/62500)), ((7079/15625),(874963/1000000)), ((2657/6250),(867777/1000000)), ((449287/1000000),(437523/500000)), ((23343/55000),(867279/1000000)), ((265527/1000000),(712731/1000000)), ((124011/1000000),(241291/500000)), ((52251/200000),(198269/400000)), ((568631/1000000),(85243/100000)), ((409517/500000),1), ((61999/500000),(31657/55000)), ((62517/500000),(207553/500000)), ((793173/1000000),1)]
def cutGroup3 : List Cut := [⟨20,10,true,(409517/500000)⟩, ⟨20,13,true,(793173/1000000)⟩, ⟨21,2,false,(874963/1000000)⟩, ⟨22,4,true,(449287/1000000)⟩, ⟨8,5,false,(867279/1000000)⟩, ⟨23,7,true,(124011/1000000)⟩, ⟨2,9,true,(568631/1000000)⟩, ⟨3,9,false,(85243/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7749/62500),(3593/6250)), ((62517/500000),(34189/62500)), ((7079/15625),(874963/1000000)), ((2657/6250),(867279/1000000)), ((449287/1000000),(874963/1000000)), ((2657/6250),(867279/1000000)), ((16691/62500),(142137/200000)), ((124011/1000000),(482379/1000000)), ((4106/15625),(198269/400000)), ((568631/1000000),(85243/100000)), ((409517/500000),1), ((61999/500000),(31657/55000)), ((62517/500000),(20647/50000)), ((793173/1000000),1)]
def cutGroup4 : List Cut := [⟨4,6,false,(142137/200000)⟩, ⟨5,6,true,(16691/62500)⟩, ⟨6,8,true,(4106/15625)⟩, ⟨24,7,false,(482379/1000000)⟩, ⟨7,12,false,(20647/50000)⟩, ⟨9,3,false,(867279/1000000)⟩, ⟨9,5,true,(2657/6250)⟩, ⟨25,4,false,(874963/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨26,0,true,(124011/1000000)⟩, ⟨27,11,true,(124011/1000000)⟩, ⟨10,2,false,(874877/1000000)⟩, ⟨11,4,false,(874877/1000000)⟩, ⟨12,12,true,(125123/1000000)⟩, ⟨13,1,true,(125123/1000000)⟩, ⟨14,3,true,(212601/500000)⟩, ⟨15,0,false,(287399/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  exact coordinate_bounds p hbox hs hstate75


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-145652351173/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-959976411/31250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((14422137659/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-352224767153/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-126053557/1953125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-322082938353/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-14109171909/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((7518592147/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-27860754061/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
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
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4240614641/6250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨145, false, (287421579233/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (30201235233/55000000000)⟩, ⟨135, false, (874877/1000000)⟩, ⟨345, false, (550212774551/1000000000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨279, false, (741099/2000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨128, false, (9138590708713/11000000000000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (374877/500000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨49, false, (838303078507/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨34, false, (830682899837/1000000000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨134, true, (3321540239/7812500000)⟩, ⟨345, true, (125123/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (3546354371203/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (838313338593/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((838313338593/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (287434869957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((287434869957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (287421579233/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((287421579233/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (4240614641/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4240614641/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (30201235233/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((30201235233/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (550212774551/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((550212774551/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (741099/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((741099/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (765659703/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((765659703/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9138590708713/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9138590708713/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5555863983/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5555863983/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (374877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((374877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875989/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875989/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (838303078507/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((838303078507/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (3165160594747/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3165160594747/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (830682899837/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((830682899837/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (197734201279/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((197734201279/343750000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (116193664211/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-116193664211/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (3321540239/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3321540239/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,1) true (212565130043/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-212565130043/500000000000))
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
    floor_seed hs (0,5,8) false (3546354371203/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-3546354371203/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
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
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 44, 35], ⟨349, true, (418387/1000000)⟩⟩, ⟨.polynomial 1, [92, 84, 90, 87, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [91, 58, 89, 62, 15], ⟨29, true, (2723/25000)⟩⟩, ⟨.polynomial 3, [71, 65, 68, 67, 19], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [90, 56, 88, 59, 27], ⟨358, true, (59861/500000)⟩⟩, ⟨.polynomial 5, [56, 50, 55, 54, 10], ⟨356, true, (66683/500000)⟩⟩, ⟨.polynomial 6, [72, 46, 71, 47, 22], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [61, 48, 59, 50, 16], ⟨148, true, (5951/50000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (5951/50000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (66683/500000)⟩, ⟨358, true, (59861/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (2723/25000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (418387/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 71, 89, 83, 33], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [98, 47, 86, 78, 21], ⟨14, true, (66817/500000)⟩⟩, ⟨.polynomial 10, [99, 39, 87, 71, 22], ⟨18, true, (105901/1000000)⟩⟩, ⟨.polynomial 11, [9, 44, 88, 62, 16], ⟨15, true, (109663/1000000)⟩⟩, ⟨.polynomial 12, [85, 39, 69, 56, 23], ⟨378, true, (70023/500000)⟩⟩, ⟨.polynomial 13, [72, 40, 70, 41, 24], ⟨678, true, (23341/250000)⟩⟩, ⟨.polynomial 14, [98, 55, 94, 66, 21], ⟨48, true, (50927/500000)⟩⟩, ⟨.polynomial 15, [87, 8, 71, 67, 19], ⟨248, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (21567/200000)⟩, ⟨48, true, (50927/500000)⟩, ⟨678, true, (23341/250000)⟩, ⟨378, true, (70023/500000)⟩, ⟨15, true, (109663/1000000)⟩, ⟨18, true, (105901/1000000)⟩, ⟨14, true, (66817/500000)⟩, ⟨357, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 54, 93, 81, 35], ⟨129, true, (113241/1000000)⟩⟩, ⟨.polynomial 17, [88, 44, 73, 61, 21], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 18, [55, 15, 94, 83, 3, 14, 28], ⟨46, true, (50309/500000)⟩⟩, ⟨.polynomial 19, [58, 75, 55, 2, 11, 1, 34], ⟨178, true, (103651/1000000)⟩⟩, ⟨.polynomial 20, [99, 15, 96, 71, 9, 14, 42], ⟨168, true, (51321/500000)⟩⟩, ⟨.polynomial 21, [91, 66, 85, 20, 89, 71, 38], ⟨456, true, (121111/1000000)⟩⟩, ⟨.polynomial 22, [90, 66, 81, 21, 89, 67, 39], ⟨467, true, (2451/25000)⟩⟩, ⟨.polynomial 23, [113, 62, 86, 13, 104, 92, 26], ⟨27, true, (8471/62500)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (8471/62500)⟩, ⟨467, true, (2451/25000)⟩, ⟨456, true, (121111/1000000)⟩, ⟨168, true, (51321/500000)⟩, ⟨178, true, (103651/1000000)⟩, ⟨46, true, (50309/500000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (113241/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [110, 63, 12, 77, 22, 66, 32], ⟨47, true, (114177/1000000)⟩⟩, ⟨.polynomial 25, [19, 102, 107, 72, 110, 58, 47], ⟨169, true, (28259/250000)⟩⟩, ⟨.polynomial 26, [2, 107, 89], ⟨25, true, (5024/15625)⟩⟩, ⟨.polynomial 27, [2, 108, 69], ⟨45, true, (300177/1000000)⟩⟩, ⟨.polynomial 28, [102, 92, 22], ⟨235, true, (159683/500000)⟩⟩, ⟨.polynomial 29, [103, 25, 74], ⟨239, true, (317143/1000000)⟩⟩, ⟨.polynomial 30, [98, 94, 8], ⟨245, true, (307111/1000000)⟩⟩, ⟨.polynomial 31, [99, 90, 8], ⟨247, true, (7101/25000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (7101/25000)⟩, ⟨245, true, (307111/1000000)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (159683/500000)⟩, ⟨45, true, (300177/1000000)⟩, ⟨25, true, (5024/15625)⟩, ⟨169, true, (28259/250000)⟩, ⟨47, true, (114177/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, true, (7101/25000)⟩, ⟨245, true, (307111/1000000)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (159683/500000)⟩, ⟨45, true, (300177/1000000)⟩, ⟨25, true, (5024/15625)⟩, ⟨169, true, (28259/250000)⟩, ⟨47, true, (114177/1000000)⟩, ⟨27, true, (8471/62500)⟩, ⟨168, true, (51321/500000)⟩, ⟨178, true, (103651/1000000)⟩, ⟨46, true, (50309/500000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (113241/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (50927/500000)⟩, ⟨678, true, (23341/250000)⟩, ⟨378, true, (70023/500000)⟩, ⟨15, true, (109663/1000000)⟩, ⟨14, true, (66817/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (5951/50000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (66683/500000)⟩, ⟨349, true, (418387/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (874877/1000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨128, false, (9138590708713/11000000000000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨134, true, (3321540239/7812500000)⟩, ⟨345, true, (125123/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 31, 32, 33, 34, 36, 37, 38, 40, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 95, 96, 97, 100, 101, 104, 106, 108, 109, 110, 113, 114, 116, 117, 118, 119, 120, 121, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [72, 12, 47], ⟨259, true, (317143/1000000)⟩⟩, ⟨.polynomial 33, [72, 71, 17], ⟨278, true, (69841/250000)⟩⟩, ⟨.polynomial 34, [22, 61, 49], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 35, [66, 63, 9], ⟨139, true, (74759/250000)⟩⟩, ⟨.polynomial 36, [21, 63, 49], ⟨389, true, (163023/500000)⟩⟩, ⟨.polynomial 37, [21, 51, 50], ⟨689, true, (69841/250000)⟩⟩, ⟨.polynomial 38, [24], ⟨13, true, (109663/1000000)⟩⟩, ⟨.polynomial 39, [65], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (109663/1000000)⟩, ⟨689, true, (69841/250000)⟩, ⟨389, true, (163023/500000)⟩, ⟨139, true, (74759/250000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨278, true, (69841/250000)⟩, ⟨259, true, (317143/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [75], ⟨145, false, (574843/1000000)⟩⟩, ⟨.polynomial 40, [73], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [54, 85, 21, 98, 53, 49], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 86, 22, 99, 95, 88, 76], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [55, 84, 94, 20, 56, 49], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 85, 95, 21, 99, 16], ⟨357, true, (17073/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 86, 96, 22, 29, 28, 70], ⟨478, true, (1503/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 85, 94, 103, 19, 16, 71], ⟨456, true, (161111/1000000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (161111/1000000)⟩, ⟨478, true, (1503/15625)⟩, ⟨357, true, (17073/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 86, 95, 104, 23, 16, 1], ⟨467, true, (12947/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 40, 100, 102, 97, 13, 67], ⟨169, true, (31741/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 6, 97, 103, 99, 80, 28], ⟨167, true, (124779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 76, 101, 26, 99, 72, 69], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 4, 93, 95, 109, 39, 38], ⟨16, true, (50361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 5, 94, 96, 95, 20], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [59, 6, 95, 97, 58, 77], ⟨469, false, (313253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 75, 35, 23, 100, 88, 18], ⟨378, true, (168661/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (168661/1000000)⟩, ⟨469, false, (313253/500000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (50361/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (124779/1000000)⟩, ⟨169, true, (31741/200000)⟩, ⟨467, true, (12947/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 18, 2, 94, 25, 80, 79], ⟨456, true, (161369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 70, 37, 23, 26, 81, 80], ⟨457, true, (1447/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 77, 88, 12, 116, 31, 115], ⟨27, true, (4147/25000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [57, 36, 15, 90, 117, 116, 114], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 10, 88, 91, 92, 25], ⟨356, true, (69297/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 11, 89, 92, 94, 50, 51], ⟨468, true, (49179/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [58, 75, 89, 6, 32, 99], ⟨279, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 82, 85, 5, 42, 114, 10], ⟨67, true, (64749/500000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (64749/500000)⟩, ⟨279, true, (34071/250000)⟩, ⟨468, true, (49179/500000)⟩, ⟨356, true, (69297/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (4147/25000)⟩, ⟨457, true, (1447/12500)⟩, ⟨456, true, (161369/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (64749/500000)⟩, ⟨279, true, (34071/250000)⟩, ⟨468, true, (49179/500000)⟩, ⟨356, true, (69297/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (4147/25000)⟩, ⟨456, true, (161369/1000000)⟩, ⟨378, true, (168661/1000000)⟩, ⟨469, false, (313253/500000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (50361/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (124779/1000000)⟩, ⟨169, true, (31741/200000)⟩, ⟨467, true, (12947/100000)⟩, ⟨357, true, (17073/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (109663/1000000)⟩, ⟨689, true, (69841/250000)⟩, ⟨47, true, (114177/1000000)⟩, ⟨168, true, (51321/500000)⟩, ⟨178, true, (103651/1000000)⟩, ⟨129, true, (113241/1000000)⟩, ⟨248, true, (21567/200000)⟩, ⟨15, true, (109663/1000000)⟩, ⟨14, true, (66817/500000)⟩, ⟨349, true, (418387/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨135, false, (874877/1000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨128, false, (9138590708713/11000000000000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨134, true, (3321540239/7812500000)⟩, ⟨345, true, (125123/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 39, 41, 42, 45, 46, 50, 51, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 117, 118, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 11, 58, 59, 2, 25, 23], ⟨678, true, (128333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 53, 59, 15, 31, 11, 84], ⟨17, true, (50089/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [34, 53, 13, 28, 64, 63, 62], ⟨457, true, (118069/1000000)⟩⟩, ⟨.polynomial 41, [89, 48], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 42, [9, 88, 79], ⟨25, true, (8797/25000)⟩⟩, ⟨.polynomial 43, [9, 87, 78], ⟨28, true, (304069/1000000)⟩⟩, ⟨.polynomial 44, [91, 6, 71], ⟨37, true, (157749/500000)⟩⟩, ⟨.polynomial 45, [92, 89, 24], ⟨38, true, (304069/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨37, true, (157749/500000)⟩, ⟨28, true, (304069/1000000)⟩, ⟨25, true, (8797/25000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (50089/500000)⟩, ⟨678, true, (128333/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [32, 92, 5], ⟨45, true, (162623/500000)⟩⟩, ⟨.polynomial 47, [93, 9, 64], ⟨56, true, (157749/500000)⟩⟩, ⟨.polynomial 48, [91, 86, 13], ⟨235, true, (162297/500000)⟩⟩, ⟨.polynomial 49, [92, 20, 75], ⟨239, true, (80571/250000)⟩⟩, ⟨.polynomial 50, [90, 88, 18], ⟨245, true, (347369/1000000)⟩⟩, ⟨.polynomial 51, [91, 87, 27], ⟨247, true, (31547/100000)⟩⟩, ⟨.polynomial 52, [89, 15, 67], ⟨259, true, (80571/250000)⟩⟩, ⟨.polynomial 53, [30, 78, 68], ⟨359, true, (40323/125000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (40323/125000)⟩, ⟨259, true, (80571/250000)⟩, ⟨247, true, (31547/100000)⟩, ⟨245, true, (347369/1000000)⟩, ⟨239, true, (80571/250000)⟩, ⟨235, true, (162297/500000)⟩, ⟨56, true, (157749/500000)⟩, ⟨45, true, (162623/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [82, 81, 28], ⟨137, true, (310779/1000000)⟩⟩, ⟨.polynomial 55, [83, 34, 42], ⟨138, true, (313711/1000000)⟩⟩, ⟨.polynomial 56, [84, 82, 31], ⟨139, true, (68941/200000)⟩⟩, ⟨.polynomial 57, [26, 82, 70], ⟨389, true, (354661/1000000)⟩⟩, ⟨.polynomial 58, [17, 79, 77], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 59, [80, 79, 32], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 60, [79, 77, 34], ⟨156, true, (310779/1000000)⟩⟩, ⟨.polynomial 61, [22, 75, 74], ⟨689, true, (314333/1000000)⟩⟩]
def state10 : List Endpoint := [⟨689, true, (314333/1000000)⟩, ⟨156, true, (310779/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (354661/1000000)⟩, ⟨139, true, (68941/200000)⟩, ⟨138, true, (313711/1000000)⟩, ⟨137, true, (310779/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [111, 96, 18, 51, 64], ⟨29, true, (59567/500000)⟩⟩, ⟨.polynomial 62, [105, 102, 13, 53, 63], ⟨234, true, (14187/125000)⟩⟩, ⟨.polynomial 3, [104, 11, 103, 102, 69], ⟨269, true, (136977/1000000)⟩⟩, ⟨.polynomial 63, [98, 9, 95, 94, 48], ⟨358, true, (143959/1000000)⟩⟩, ⟨.polynomial 5, [95, 92, 12, 94, 64], ⟨356, true, (6967/50000)⟩⟩, ⟨.polynomial 64, [25, 90, 20, 97, 48], ⟨48, true, (39399/200000)⟩⟩, ⟨.polynomial 65, [4, 91, 17, 98, 49], ⟨248, true, (70033/500000)⟩⟩, ⟨.polynomial 7, [101, 92, 99, 10, 50], ⟨148, true, (221627/1000000)⟩⟩]
def state11 : List Endpoint := [⟨148, true, (221627/1000000)⟩, ⟨248, true, (70033/500000)⟩, ⟨48, true, (39399/200000)⟩, ⟨356, true, (6967/50000)⟩, ⟨358, true, (143959/1000000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨234, true, (14187/125000)⟩, ⟨29, true, (59567/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [100, 92, 63, 93, 51], ⟨489, true, (155421/1000000)⟩⟩, ⟨.polynomial 8, [119, 108, 117, 22, 82], ⟨357, true, (17161/125000)⟩⟩, ⟨.polynomial 67, [120, 90, 63, 18, 71], ⟨59, true, (114207/1000000)⟩⟩, ⟨.polynomial 68, [102, 96, 7, 14, 68], ⟨345, true, (64603/500000)⟩⟩, ⟨.polynomial 69, [8, 96, 20, 97, 55], ⟨589, true, (4431/31250)⟩⟩, ⟨.polynomial 9, [124, 15, 120, 116, 76], ⟨14, true, (17299/125000)⟩⟩, ⟨.polynomial 11, [60, 94, 121, 105, 74], ⟨15, true, (22031/200000)⟩⟩, ⟨.polynomial 17, [27, 90, 111, 102, 74], ⟨279, true, (136977/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (136977/1000000)⟩, ⟨15, true, (22031/200000)⟩, ⟨14, true, (17299/125000)⟩, ⟨589, true, (4431/31250)⟩, ⟨345, true, (64603/500000)⟩, ⟨59, true, (114207/1000000)⟩, ⟨357, true, (17161/125000)⟩, ⟨489, true, (155421/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (136977/1000000)⟩, ⟨15, true, (22031/200000)⟩, ⟨14, true, (17299/125000)⟩, ⟨589, true, (4431/31250)⟩, ⟨345, true, (64603/500000)⟩, ⟨59, true, (114207/1000000)⟩, ⟨357, true, (17161/125000)⟩, ⟨489, true, (155421/1000000)⟩, ⟨148, true, (221627/1000000)⟩, ⟨248, true, (70033/500000)⟩, ⟨48, true, (39399/200000)⟩, ⟨356, true, (6967/50000)⟩, ⟨358, true, (143959/1000000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨29, true, (59567/500000)⟩, ⟨689, true, (314333/1000000)⟩, ⟨156, true, (310779/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (354661/1000000)⟩, ⟨139, true, (68941/200000)⟩, ⟨137, true, (310779/1000000)⟩, ⟨247, true, (31547/100000)⟩, ⟨245, true, (347369/1000000)⟩, ⟨56, true, (157749/500000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (157749/500000)⟩, ⟨25, true, (8797/25000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨17, true, (50089/500000)⟩, ⟨678, true, (128333/1000000)⟩, ⟨468, true, (49179/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (4147/25000)⟩, ⟨469, false, (313253/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩, ⟨13, true, (109663/1000000)⟩, ⟨47, true, (114177/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨135, false, (874877/1000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨134, true, (3321540239/7812500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 26, 27, 30, 32, 33, 35, 37, 38, 39, 42, 44, 45, 48, 51, 56, 57, 58, 59, 60, 62, 64, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [81, 59, 0, 7, 48], ⟨479, true, (49053/500000)⟩⟩, ⟨.polynomial 71, [69, 26, 13, 42, 75, 89, 39], ⟨78, true, (88933/500000)⟩⟩, ⟨.polynomial 72, [17, 24, 5, 84, 64, 11, 53], ⟨568, true, (36909/200000)⟩⟩, ⟨.polynomial 73, [76, 34, 4, 88, 43, 83, 58], ⟨126, true, (4681/40000)⟩⟩, ⟨.polynomial 74, [72, 89, 16, 86, 78, 84, 42], ⟨268, true, (100281/1000000)⟩⟩, ⟨.polynomial 18, [35, 19, 91, 86, 15, 18, 53], ⟨46, true, (118009/1000000)⟩⟩, ⟨.polynomial 75, [29, 25, 68, 46, 11, 78, 53], ⟨69, true, (171419/1000000)⟩⟩, ⟨.polynomial 76, [16, 77, 14, 92, 88, 43, 55], ⟨346, true, (125069/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (125069/1000000)⟩, ⟨69, true, (171419/1000000)⟩, ⟨46, true, (118009/1000000)⟩, ⟨268, true, (100281/1000000)⟩, ⟨126, true, (4681/40000)⟩, ⟨568, true, (36909/200000)⟩, ⟨78, true, (88933/500000)⟩, ⟨479, true, (49053/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [98, 74, 9, 83, 48, 35, 55], ⟨47, true, (117831/1000000)⟩⟩, ⟨.polynomial 77, [18, 70, 16, 88, 86, 36, 60], ⟨578, true, (125069/1000000)⟩⟩, ⟨.polynomial 78, [78, 30, 22, 76, 84, 75, 48], ⟨178, true, (166469/1000000)⟩⟩, ⟨.polynomial 79, [84, 97, 12, 47, 51, 8, 66], ⟨168, true, (11177/100000)⟩⟩, ⟨.polynomial 80, [43, 6, 94], ⟨24, true, (164539/500000)⟩⟩, ⟨.polynomial 81, [102, 7, 5], ⟨34, true, (168039/500000)⟩⟩, ⟨.polynomial 27, [5, 102, 41], ⟨45, true, (3289/10000)⟩⟩, ⟨.polynomial 28, [100, 95, 26], ⟨235, true, (16267/50000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (16267/50000)⟩, ⟨45, true, (3289/10000)⟩, ⟨34, true, (168039/500000)⟩, ⟨24, true, (164539/500000)⟩, ⟨168, true, (11177/100000)⟩, ⟨178, true, (166469/1000000)⟩, ⟨578, true, (125069/1000000)⟩, ⟨47, true, (117831/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [95, 16, 77], ⟨259, true, (322977/1000000)⟩⟩, ⟨.polynomial 82, [13, 12, 5], ⟨128, true, (82269/250000)⟩⟩, ⟨.polynomial 33, [96, 13, 47], ⟨278, true, (160807/500000)⟩⟩, ⟨.polynomial 83, [94, 88, 18], ⟨349, true, (423493/1000000)⟩⟩, ⟨.polynomial 34, [26, 89, 81], ⟨359, true, (40411/125000)⟩⟩, ⟨.polynomial 84, [10, 55, 80], ⟨189, true, (188769/500000)⟩⟩, ⟨.polynomial 85, [84, 59], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 38, [24], ⟨13, true, (22031/200000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (22031/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨189, true, (188769/500000)⟩, ⟨359, true, (40411/125000)⟩, ⟨349, true, (423493/1000000)⟩, ⟨278, true, (160807/500000)⟩, ⟨128, true, (82269/250000)⟩, ⟨259, true, (322977/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [41], ⟨134, false, (695931/1000000)⟩⟩, ⟨.polynomial 40, [29], ⟨135, false, (435397/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 108, 20, 57, 50, 110, 100], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 106, 115, 59, 117, 11], ⟨357, true, (137389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 107, 116, 60, 38, 37, 96], ⟨478, true, (1417/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 24, 115, 60, 14, 51, 97], ⟨456, true, (701/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 25, 116, 61, 32, 113, 38], ⟨146, true, (40367/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 26, 117, 62, 22, 52, 2], ⟨467, true, (29363/200000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (29363/200000)⟩, ⟨146, true, (40367/200000)⟩, ⟨456, true, (701/4000)⟩, ⟨478, true, (1417/12500)⟩, ⟨357, true, (137389/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (435397/500000)⟩, ⟨134, false, (695931/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 43, 55, 121, 119, 51, 96], ⟨169, true, (183769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 6, 119, 122, 61, 53, 22], ⟨167, true, (36231/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 24, 32, 122, 121, 98, 12], ⟨179, true, (15401/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [87, 5, 115, 117, 126, 37, 36], ⟨16, true, (10143/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 6, 116, 118, 117, 19], ⟨269, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 36, 37, 58, 121, 111, 55], ⟨378, true, (187351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 53, 1, 33, 60, 106, 105], ⟨456, true, (184391/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [87, 98, 39, 20, 61, 107, 106], ⟨457, true, (120039/1000000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (120039/1000000)⟩, ⟨456, true, (184391/1000000)⟩, ⟨378, true, (187351/1000000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (10143/100000)⟩, ⟨179, true, (15401/125000)⟩, ⟨167, true, (36231/250000)⟩, ⟨169, true, (183769/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨457, true, (120039/1000000)⟩, ⟨456, true, (184391/1000000)⟩, ⟨378, true, (187351/1000000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (10143/100000)⟩, ⟨179, true, (15401/125000)⟩, ⟨167, true, (36231/250000)⟩, ⟨169, true, (183769/1000000)⟩, ⟨467, true, (29363/200000)⟩, ⟨146, true, (40367/200000)⟩, ⟨357, true, (137389/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (435397/500000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨13, true, (22031/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨359, true, (40411/125000)⟩, ⟨349, true, (423493/1000000)⟩, ⟨128, true, (82269/250000)⟩, ⟨34, true, (168039/500000)⟩, ⟨24, true, (164539/500000)⟩, ⟨168, true, (11177/100000)⟩, ⟨178, true, (166469/1000000)⟩, ⟨47, true, (117831/1000000)⟩, ⟨346, true, (125069/1000000)⟩, ⟨69, true, (171419/1000000)⟩, ⟨46, true, (118009/1000000)⟩, ⟨479, true, (49053/500000)⟩, ⟨14, true, (17299/125000)⟩, ⟨345, true, (64603/500000)⟩, ⟨489, true, (155421/1000000)⟩, ⟨148, true, (221627/1000000)⟩, ⟨248, true, (70033/500000)⟩, ⟨356, true, (6967/50000)⟩, ⟨689, true, (314333/1000000)⟩, ⟨156, true, (310779/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨137, true, (310779/1000000)⟩, ⟨56, true, (157749/500000)⟩, ⟨25, true, (8797/25000)⟩, ⟨469, false, (313253/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨134, true, (3321540239/7812500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 22, 26, 27, 28, 29, 31, 32, 33, 34, 39, 42, 44, 47, 48, 49, 51, 55, 56, 57, 60, 63, 66, 73, 75, 78, 79, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 73, 24, 93, 20, 92], ⟨26, true, (31137/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 36, 74, 34, 43, 44], ⟨456, false, (417503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 68, 39, 12, 95, 41, 94], ⟨27, true, (11587/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [51, 10, 74, 76, 77, 19], ⟨356, true, (139437/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 11, 75, 77, 79, 35, 34], ⟨468, true, (59593/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 12, 76, 78, 17, 70], ⟨156, false, (154833/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 72, 73, 6, 32, 44, 10], ⟨67, true, (17343/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 12, 34, 74, 2, 28, 41], ⟨678, true, (146129/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (146129/1000000)⟩, ⟨67, true, (17343/125000)⟩, ⟨156, false, (154833/250000)⟩, ⟨468, true, (59593/500000)⟩, ⟨356, true, (139437/1000000)⟩, ⟨27, true, (11587/62500)⟩, ⟨456, false, (417503/1000000)⟩, ⟨26, true, (31137/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 69, 35, 16, 36, 12, 96], ⟨17, true, (50529/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 15, 73, 75, 78, 40, 4], ⟨478, true, (58123/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [54, 70, 15, 32, 46, 79, 78], ⟨457, true, (15181/125000)⟩⟩, ⟨.polynomial 42, [8, 100, 91], ⟨25, true, (5803/15625)⟩⟩, ⟨.polynomial 44, [102, 5, 84], ⟨37, true, (40593/125000)⟩⟩, ⟨.polynomial 45, [103, 100, 24], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 46, [37, 103, 3], ⟨45, true, (332279/1000000)⟩⟩, ⟨.polynomial 47, [104, 8, 79], ⟨56, true, (40593/125000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (40593/125000)⟩, ⟨45, true, (332279/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (40593/125000)⟩, ⟨25, true, (5803/15625)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (58123/500000)⟩, ⟨17, true, (50529/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [102, 97, 12], ⟨235, true, (325437/1000000)⟩⟩, ⟨.polynomial 49, [103, 20, 88], ⟨239, true, (32307/100000)⟩⟩, ⟨.polynomial 50, [101, 99, 19], ⟨245, true, (370391/1000000)⟩⟩, ⟨.polynomial 51, [102, 98, 27], ⟨247, true, (66563/200000)⟩⟩, ⟨.polynomial 53, [30, 90, 82], ⟨359, true, (323389/1000000)⟩⟩, ⟨.polynomial 54, [94, 93, 27], ⟨137, true, (82731/250000)⟩⟩, ⟨.polynomial 55, [95, 33, 43], ⟨138, true, (163109/500000)⟩⟩, ⟨.polynomial 56, [96, 94, 30], ⟨139, true, (369769/1000000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (369769/1000000)⟩, ⟨138, true, (163109/500000)⟩, ⟨137, true, (82731/250000)⟩, ⟨359, true, (323389/1000000)⟩, ⟨247, true, (66563/200000)⟩, ⟨245, true, (370391/1000000)⟩, ⟨239, true, (32307/100000)⟩, ⟨235, true, (325437/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [26, 94, 84], ⟨389, true, (373351/1000000)⟩⟩, ⟨.polynomial 58, [14, 92, 91], ⟨145, true, (38431/125000)⟩⟩, ⟨.polynomial 59, [93, 53, 31], ⟨149, true, (157157/500000)⟩⟩, ⟨.polynomial 86, [35, 54, 88], ⟨469, true, (337921/1000000)⟩⟩, ⟨.polynomial 60, [94, 92, 34], ⟨156, true, (82731/250000)⟩⟩, ⟨.polynomial 87, [51, 34, 89], ⟨189, true, (382677/1000000)⟩⟩, ⟨.polynomial 61, [22, 91, 90], ⟨689, true, (332129/1000000)⟩⟩, ⟨.polynomial 62, [116, 113, 13, 63, 80], ⟨234, true, (25099/200000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (25099/200000)⟩, ⟨689, true, (332129/1000000)⟩, ⟨189, true, (382677/1000000)⟩, ⟨156, true, (82731/250000)⟩, ⟨469, true, (337921/1000000)⟩, ⟨149, true, (157157/500000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (373351/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [61, 9, 107, 106, 45], ⟨358, true, (153307/1000000)⟩⟩, ⟨.polynomial 5, [107, 104, 12, 106, 81], ⟨356, true, (2789/20000)⟩⟩, ⟨.polynomial 64, [53, 103, 19, 109, 76], ⟨48, true, (25391/125000)⟩⟩, ⟨.polynomial 65, [3, 104, 16, 110, 77], ⟨248, true, (15071/100000)⟩⟩, ⟨.polynomial 7, [113, 105, 111, 10, 78], ⟨148, true, (111327/500000)⟩⟩, ⟨.polynomial 66, [112, 105, 54, 106, 79], ⟨489, true, (156973/1000000)⟩⟩, ⟨.polynomial 8, [129, 118, 127, 21, 96], ⟨357, true, (68701/500000)⟩⟩, ⟨.polynomial 68, [113, 108, 6, 13, 84], ⟨345, true, (26643/200000)⟩⟩]
def state22 : List Endpoint := [⟨345, true, (26643/200000)⟩, ⟨357, true, (68701/500000)⟩, ⟨489, true, (156973/1000000)⟩, ⟨148, true, (111327/500000)⟩, ⟨248, true, (15071/100000)⟩, ⟨48, true, (25391/125000)⟩, ⟨356, true, (2789/20000)⟩, ⟨358, true, (153307/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨345, true, (26643/200000)⟩, ⟨357, true, (68701/500000)⟩, ⟨489, true, (156973/1000000)⟩, ⟨148, true, (111327/500000)⟩, ⟨248, true, (15071/100000)⟩, ⟨48, true, (25391/125000)⟩, ⟨356, true, (2789/20000)⟩, ⟨358, true, (153307/1000000)⟩, ⟨689, true, (332129/1000000)⟩, ⟨189, true, (382677/1000000)⟩, ⟨156, true, (82731/250000)⟩, ⟨469, true, (337921/1000000)⟩, ⟨149, true, (157157/500000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (373351/1000000)⟩, ⟨139, true, (369769/1000000)⟩, ⟨137, true, (82731/250000)⟩, ⟨359, true, (323389/1000000)⟩, ⟨247, true, (66563/200000)⟩, ⟨245, true, (370391/1000000)⟩, ⟨239, true, (32307/100000)⟩, ⟨56, true, (40593/125000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (40593/125000)⟩, ⟨25, true, (5803/15625)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (58123/500000)⟩, ⟨17, true, (50529/500000)⟩, ⟨678, true, (146129/1000000)⟩, ⟨27, true, (11587/62500)⟩, ⟨456, false, (417503/1000000)⟩, ⟨26, true, (31137/250000)⟩, ⟨456, true, (184391/1000000)⟩, ⟨179, true, (15401/125000)⟩, ⟨467, true, (29363/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (435397/500000)⟩, ⟨13, true, (22031/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨128, true, (82269/250000)⟩, ⟨47, true, (117831/1000000)⟩, ⟨69, true, (171419/1000000)⟩, ⟨469, false, (313253/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 41, 45, 48, 51, 52, 54, 55, 58, 63, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [7, 70, 17, 71, 44], ⟨589, true, (72439/500000)⟩⟩, ⟨.polynomial 9, [94, 13, 90, 86, 53], ⟨14, true, (140337/1000000)⟩⟩, ⟨.polynomial 10, [95, 11, 91, 41, 54], ⟨18, true, (135081/1000000)⟩⟩, ⟨.polynomial 11, [40, 70, 92, 79, 53], ⟨15, true, (110223/1000000)⟩⟩, ⟨.polynomial 88, [88, 69, 86, 15, 34], ⟨269, true, (6871/50000)⟩⟩, ⟨.polynomial 17, [25, 67, 84, 77, 54], ⟨279, true, (137083/1000000)⟩⟩, ⟨.polynomial 70, [89, 68, 0, 8, 57], ⟨479, true, (1537/15625)⟩⟩, ⟨.polynomial 89, [11, 48, 9, 38, 90, 95, 58], ⟨46, true, (7853/62500)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (7853/62500)⟩, ⟨479, true, (1537/15625)⟩, ⟨279, true, (137083/1000000)⟩, ⟨269, true, (6871/50000)⟩, ⟨15, true, (110223/1000000)⟩, ⟨18, true, (135081/1000000)⟩, ⟨14, true, (140337/1000000)⟩, ⟨589, true, (72439/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [79, 31, 15, 48, 85, 98, 52], ⟨78, true, (37199/200000)⟩⟩, ⟨.polynomial 72, [17, 28, 8, 93, 74, 13, 63], ⟨568, true, (204073/1000000)⟩⟩, ⟨.polynomial 73, [86, 41, 6, 97, 47, 92, 68], ⟨126, true, (7639/62500)⟩⟩, ⟨.polynomial 74, [82, 98, 18, 95, 88, 93, 55], ⟨268, true, (51561/500000)⟩⟩, ⟨.polynomial 75, [33, 27, 77, 49, 50, 87, 48], ⟨69, true, (92799/500000)⟩⟩, ⟨.polynomial 76, [17, 86, 15, 100, 96, 48, 64], ⟨346, true, (64523/500000)⟩⟩, ⟨.polynomial 24, [106, 83, 10, 92, 51, 39, 50], ⟨47, true, (7431/62500)⟩⟩, ⟨.polynomial 77, [19, 79, 17, 96, 94, 40, 69], ⟨578, true, (64523/500000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (64523/500000)⟩, ⟨47, true, (7431/62500)⟩, ⟨346, true, (64523/500000)⟩, ⟨69, true, (92799/500000)⟩, ⟨268, true, (51561/500000)⟩, ⟨126, true, (7639/62500)⟩, ⟨568, true, (204073/1000000)⟩, ⟨78, true, (37199/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [87, 32, 23, 85, 93, 84, 60], ⟨178, true, (21929/125000)⟩⟩, ⟨.polynomial 79, [93, 105, 13, 52, 54, 7, 75], ⟨168, true, (7173/62500)⟩⟩, ⟨.polynomial 90, [110, 51, 14, 90, 55, 82, 54], ⟨79, true, (121729/1000000)⟩⟩, ⟨.polynomial 80, [50, 11, 103], ⟨24, true, (85799/250000)⟩⟩, ⟨.polynomial 81, [111, 12, 6], ⟨34, true, (173847/500000)⟩⟩, ⟨.polynomial 91, [12, 2, 83], ⟨89, true, (100181/250000)⟩⟩, ⟨.polynomial 28, [109, 104, 28], ⟨235, true, (6509/20000)⟩⟩, ⟨.polynomial 29, [110, 18, 96], ⟨239, true, (16171/50000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (16171/50000)⟩, ⟨235, true, (6509/20000)⟩, ⟨89, true, (100181/250000)⟩, ⟨34, true, (173847/500000)⟩, ⟨24, true, (85799/250000)⟩, ⟨79, true, (121729/1000000)⟩, ⟨168, true, (7173/62500)⟩, ⟨178, true, (21929/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [13, 12, 6], ⟨128, true, (170057/500000)⟩⟩, ⟨.polynomial 33, [105, 13, 53], ⟨278, true, (342251/1000000)⟩⟩, ⟨.polynomial 83, [104, 98, 19], ⟨349, true, (84751/200000)⟩⟩, ⟨.polynomial 34, [28, 99, 91], ⟨359, true, (161701/500000)⟩⟩, ⟨.polynomial 92, [62, 21, 91], ⟨469, true, (338183/1000000)⟩⟩, ⟨.polynomial 84, [12, 62, 91], ⟨189, true, (9791/25000)⟩⟩, ⟨.polynomial 38, [26], ⟨13, true, (110223/1000000)⟩⟩, ⟨.polynomial 39, [44], ⟨134, false, (86569/125000)⟩⟩]
def state26 : List Endpoint := [⟨134, false, (86569/125000)⟩, ⟨13, true, (110223/1000000)⟩, ⟨189, true, (9791/25000)⟩, ⟨469, true, (338183/1000000)⟩, ⟨359, true, (161701/500000)⟩, ⟨349, true, (84751/200000)⟩, ⟨278, true, (342251/1000000)⟩, ⟨128, true, (170057/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [32], ⟨135, false, (173357/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [94, 117, 25, 64, 55, 119, 110], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 115, 124, 63, 126, 11], ⟨357, true, (34351/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 23, 123, 66, 33, 120, 38], ⟨146, true, (51051/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 24, 124, 67, 21, 54, 62], ⟨467, true, (75867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 43, 58, 128, 126, 52, 104], ⟨169, true, (195733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [95, 4, 126, 129, 65, 54, 21], ⟨167, true, (9389/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [95, 23, 30, 129, 128, 106, 9], ⟨179, true, (24941/200000)⟩⟩]
def state27 : List Endpoint := [⟨179, true, (24941/200000)⟩, ⟨167, true, (9389/62500)⟩, ⟨169, true, (195733/1000000)⟩, ⟨467, true, (75867/500000)⟩, ⟨146, true, (51051/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (173357/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨179, true, (24941/200000)⟩, ⟨167, true, (9389/62500)⟩, ⟨169, true, (195733/1000000)⟩, ⟨467, true, (75867/500000)⟩, ⟨146, true, (51051/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨135, false, (173357/200000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (110223/1000000)⟩, ⟨469, true, (338183/1000000)⟩, ⟨359, true, (161701/500000)⟩, ⟨349, true, (84751/200000)⟩, ⟨278, true, (342251/1000000)⟩, ⟨128, true, (170057/500000)⟩, ⟨239, true, (16171/50000)⟩, ⟨89, true, (100181/250000)⟩, ⟨34, true, (173847/500000)⟩, ⟨24, true, (85799/250000)⟩, ⟨168, true, (7173/62500)⟩, ⟨178, true, (21929/125000)⟩, ⟨578, true, (64523/500000)⟩, ⟨47, true, (7431/62500)⟩, ⟨346, true, (64523/500000)⟩, ⟨69, true, (92799/500000)⟩, ⟨268, true, (51561/500000)⟩, ⟨479, true, (1537/15625)⟩, ⟨279, true, (137083/1000000)⟩, ⟨269, true, (6871/50000)⟩, ⟨15, true, (110223/1000000)⟩, ⟨18, true, (135081/1000000)⟩, ⟨14, true, (140337/1000000)⟩, ⟨345, true, (26643/200000)⟩, ⟨489, true, (156973/1000000)⟩, ⟨148, true, (111327/500000)⟩, ⟨248, true, (15071/100000)⟩, ⟨48, true, (25391/125000)⟩, ⟨356, true, (2789/20000)⟩, ⟨689, true, (332129/1000000)⟩, ⟨156, true, (82731/250000)⟩, ⟨389, true, (373351/1000000)⟩, ⟨137, true, (82731/250000)⟩, ⟨247, true, (66563/200000)⟩, ⟨245, true, (370391/1000000)⟩, ⟨56, true, (40593/125000)⟩, ⟨25, true, (5803/15625)⟩, ⟨456, true, (184391/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨469, false, (313253/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (574843/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 45, 46, 48, 50, 54, 56, 58, 59, 61, 64, 72, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 45, 86, 88, 97, 30, 28], ⟨16, true, (101701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 10, 28, 89, 91, 82, 40], ⟨368, true, (122801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 27, 28, 43, 92, 83, 41], ⟨378, true, (199649/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 40, 30, 27, 45, 78, 77], ⟨456, true, (39661/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 70, 30, 16, 46, 79, 78], ⟨457, true, (61243/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 84, 27, 103, 22, 102], ⟨26, true, (126597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 44, 85, 42, 55, 56], ⟨456, false, (410527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 79, 47, 12, 105, 51, 104], ⟨27, true, (39857/200000)⟩⟩]
def state28 : List Endpoint := [⟨27, true, (39857/200000)⟩, ⟨456, false, (410527/1000000)⟩, ⟨26, true, (126597/1000000)⟩, ⟨457, true, (61243/500000)⟩, ⟨456, true, (39661/200000)⟩, ⟨378, true, (199649/1000000)⟩, ⟨368, true, (122801/1000000)⟩, ⟨16, true, (101701/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 10, 85, 87, 88, 18], ⟨356, true, (34863/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [64, 11, 86, 88, 90, 42, 41], ⟨468, true, (119539/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [64, 76, 86, 7, 24, 93], ⟨279, true, (13713/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 11, 36, 84, 46, 40, 26], ⟨78, true, (12051/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 12, 37, 85, 2, 30, 49], ⟨678, true, (75483/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [60, 80, 38, 16, 43, 12, 106], ⟨17, true, (6337/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [66, 33, 34, 86, 57, 13, 106], ⟨67, true, (28567/200000)⟩⟩, ⟨.polynomial 42, [7, 109, 100], ⟨25, true, (77057/200000)⟩⟩]
def state29 : List Endpoint := [⟨25, true, (77057/200000)⟩, ⟨67, true, (28567/200000)⟩, ⟨17, true, (6337/62500)⟩, ⟨678, true, (75483/500000)⟩, ⟨78, true, (12051/62500)⟩, ⟨279, true, (13713/100000)⟩, ⟨468, true, (119539/1000000)⟩, ⟨356, true, (34863/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [37, 110, 11], ⟨45, true, (167191/500000)⟩⟩, ⟨.polynomial 47, [111, 2, 87], ⟨56, true, (65767/200000)⟩⟩, ⟨.polynomial 50, [106, 104, 14], ⟨245, true, (76861/200000)⟩⟩, ⟨.polynomial 51, [107, 103, 22], ⟨247, true, (168867/500000)⟩⟩, ⟨.polynomial 93, [42, 99, 24], ⟨134, true, (341/800)⟩⟩, ⟨.polynomial 53, [26, 97, 89], ⟨359, true, (80851/250000)⟩⟩, ⟨.polynomial 54, [101, 100, 23], ⟨137, true, (10507/31250)⟩⟩, ⟨.polynomial 55, [102, 21, 41], ⟨138, true, (330569/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (330569/1000000)⟩, ⟨137, true, (10507/31250)⟩, ⟨359, true, (80851/250000)⟩, ⟨134, true, (341/800)⟩, ⟨247, true, (168867/500000)⟩, ⟨245, true, (76861/200000)⟩, ⟨56, true, (65767/200000)⟩, ⟨45, true, (167191/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨138, true, (330569/1000000)⟩, ⟨137, true, (10507/31250)⟩, ⟨359, true, (80851/250000)⟩, ⟨134, true, (341/800)⟩, ⟨247, true, (168867/500000)⟩, ⟨245, true, (76861/200000)⟩, ⟨56, true, (65767/200000)⟩, ⟨45, true, (167191/500000)⟩, ⟨25, true, (77057/200000)⟩, ⟨17, true, (6337/62500)⟩, ⟨678, true, (75483/500000)⟩, ⟨78, true, (12051/62500)⟩, ⟨279, true, (13713/100000)⟩, ⟨356, true, (34863/250000)⟩, ⟨27, true, (39857/200000)⟩, ⟨456, false, (410527/1000000)⟩, ⟨26, true, (126597/1000000)⟩, ⟨457, true, (61243/500000)⟩, ⟨456, true, (39661/200000)⟩, ⟨378, true, (199649/1000000)⟩, ⟨368, true, (122801/1000000)⟩, ⟨179, true, (24941/200000)⟩, ⟨167, true, (9389/62500)⟩, ⟨169, true, (195733/1000000)⟩, ⟨467, true, (75867/500000)⟩, ⟨146, true, (51051/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨135, false, (173357/200000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (110223/1000000)⟩, ⟨349, true, (84751/200000)⟩, ⟨128, true, (170057/500000)⟩, ⟨239, true, (16171/50000)⟩, ⟨34, true, (173847/500000)⟩, ⟨178, true, (21929/125000)⟩, ⟨69, true, (92799/500000)⟩, ⟨479, true, (1537/15625)⟩, ⟨345, true, (26643/200000)⟩, ⟨248, true, (15071/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 40, 43, 47, 49, 55, 58, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [70, 68, 23], ⟨139, true, (381733/1000000)⟩⟩, ⟨.polynomial 57, [20, 68, 58], ⟨389, true, (385649/1000000)⟩⟩, ⟨.polynomial 58, [19, 66, 65], ⟨145, true, (154243/500000)⟩⟩, ⟨.polynomial 59, [67, 39, 24], ⟨149, true, (316073/1000000)⟩⟩, ⟨.polynomial 86, [28, 40, 62], ⟨469, true, (171551/500000)⟩⟩, ⟨.polynomial 60, [68, 66, 27], ⟨156, true, (10507/31250)⟩⟩, ⟨.polynomial 87, [40, 27, 63], ⟨189, true, (393137/1000000)⟩⟩, ⟨.polynomial 61, [17, 65, 64], ⟨689, true, (168483/500000)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (168483/500000)⟩, ⟨189, true, (393137/1000000)⟩, ⟨156, true, (10507/31250)⟩, ⟨469, true, (171551/500000)⟩, ⟨149, true, (316073/1000000)⟩, ⟨145, true, (154243/500000)⟩, ⟨389, true, (385649/1000000)⟩, ⟨139, true, (381733/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [89, 86, 40, 46, 55], ⟨234, true, (64743/500000)⟩⟩, ⟨.polynomial 63, [46, 9, 81, 80, 37], ⟨358, true, (7839/50000)⟩⟩, ⟨.polynomial 64, [43, 76, 17, 82, 51], ⟨48, true, (207297/1000000)⟩⟩, ⟨.polynomial 65, [2, 77, 16, 83, 52], ⟨248, true, (19519/125000)⟩⟩, ⟨.polynomial 7, [15, 78, 84, 9, 53], ⟨148, true, (111651/500000)⟩⟩, ⟨.polynomial 66, [85, 78, 43, 79, 54], ⟨489, true, (39263/250000)⟩⟩, ⟨.polynomial 68, [85, 80, 4, 11, 57], ⟨345, true, (67341/500000)⟩⟩, ⟨.polynomial 69, [5, 80, 17, 81, 56], ⟨589, true, (72969/500000)⟩⟩]
def state32 : List Endpoint := [⟨589, true, (72969/500000)⟩, ⟨345, true, (67341/500000)⟩, ⟨489, true, (39263/250000)⟩, ⟨148, true, (111651/500000)⟩, ⟨248, true, (19519/125000)⟩, ⟨48, true, (207297/1000000)⟩, ⟨358, true, (7839/50000)⟩, ⟨234, true, (64743/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 9, [104, 12, 100, 96, 64], ⟨14, true, (14067/100000)⟩⟩, ⟨.polynomial 10, [105, 10, 101, 48, 65], ⟨18, true, (139161/1000000)⟩⟩, ⟨.polynomial 11, [47, 80, 102, 89, 64], ⟨15, true, (13779/125000)⟩⟩, ⟨.polynomial 88, [98, 79, 96, 14, 34], ⟨269, true, (140929/1000000)⟩⟩, ⟨.polynomial 70, [98, 77, 32, 6, 67], ⟨479, true, (98389/1000000)⟩⟩, ⟨.polynomial 89, [9, 56, 7, 37, 99, 104, 68], ⟨46, true, (16203/125000)⟩⟩, ⟨.polynomial 72, [14, 27, 6, 101, 82, 10, 72], ⟨568, true, (13333/62500)⟩⟩, ⟨.polynomial 73, [94, 39, 4, 105, 52, 100, 77], ⟨126, true, (61929/500000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (61929/500000)⟩, ⟨568, true, (13333/62500)⟩, ⟨46, true, (16203/125000)⟩, ⟨479, true, (98389/1000000)⟩, ⟨269, true, (140929/1000000)⟩, ⟨15, true, (13779/125000)⟩, ⟨18, true, (139161/1000000)⟩, ⟨14, true, (14067/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [90, 106, 14, 103, 96, 101, 65], ⟨268, true, (52089/500000)⟩⟩, ⟨.polynomial 75, [31, 24, 85, 54, 64, 95, 52], ⟨69, true, (192763/1000000)⟩⟩, ⟨.polynomial 76, [14, 94, 12, 108, 104, 46, 73], ⟨346, true, (65353/500000)⟩⟩, ⟨.polynomial 24, [114, 91, 8, 100, 56, 44, 54], ⟨47, true, (11959/100000)⟩⟩, ⟨.polynomial 77, [16, 87, 14, 104, 102, 45, 78], ⟨578, true, (16307/125000)⟩⟩, ⟨.polynomial 78, [95, 30, 19, 93, 101, 92, 70], ⟨178, true, (178099/1000000)⟩⟩, ⟨.polynomial 79, [101, 113, 11, 50, 59, 7, 84], ⟨168, true, (116121/1000000)⟩⟩, ⟨.polynomial 90, [118, 52, 12, 98, 60, 90, 58], ⟨79, true, (123499/1000000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (123499/1000000)⟩, ⟨168, true, (116121/1000000)⟩, ⟨178, true, (178099/1000000)⟩, ⟨578, true, (16307/125000)⟩, ⟨47, true, (11959/100000)⟩, ⟨346, true, (65353/500000)⟩, ⟨69, true, (192763/1000000)⟩, ⟨268, true, (52089/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 80, [48, 10, 111], ⟨24, true, (349221/1000000)⟩⟩, ⟨.polynomial 81, [119, 11, 6], ⟨34, true, (35333/100000)⟩⟩, ⟨.polynomial 91, [45, 2, 91], ⟨89, true, (81863/200000)⟩⟩, ⟨.polynomial 29, [117, 15, 103], ⟨239, true, (326929/1000000)⟩⟩, ⟨.polynomial 82, [12, 11, 5], ⟨128, true, (344157/1000000)⟩⟩, ⟨.polynomial 33, [112, 12, 47], ⟨278, true, (21759/62500)⟩⟩, ⟨.polynomial 94, [11, 108, 63], ⟨134, true, (42791/100000)⟩⟩, ⟨.polynomial 83, [112, 106, 18], ⟨349, true, (13243/31250)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (13243/31250)⟩, ⟨134, true, (42791/100000)⟩, ⟨278, true, (21759/62500)⟩, ⟨128, true, (344157/1000000)⟩, ⟨239, true, (326929/1000000)⟩, ⟨89, true, (81863/200000)⟩, ⟨34, true, (35333/100000)⟩, ⟨24, true, (349221/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨349, true, (13243/31250)⟩, ⟨134, true, (42791/100000)⟩, ⟨278, true, (21759/62500)⟩, ⟨128, true, (344157/1000000)⟩, ⟨239, true, (326929/1000000)⟩, ⟨89, true, (81863/200000)⟩, ⟨34, true, (35333/100000)⟩, ⟨24, true, (349221/1000000)⟩, ⟨168, true, (116121/1000000)⟩, ⟨178, true, (178099/1000000)⟩, ⟨578, true, (16307/125000)⟩, ⟨47, true, (11959/100000)⟩, ⟨346, true, (65353/500000)⟩, ⟨69, true, (192763/1000000)⟩, ⟨268, true, (52089/500000)⟩, ⟨479, true, (98389/1000000)⟩, ⟨269, true, (140929/1000000)⟩, ⟨15, true, (13779/125000)⟩, ⟨18, true, (139161/1000000)⟩, ⟨14, true, (14067/100000)⟩, ⟨345, true, (67341/500000)⟩, ⟨489, true, (39263/250000)⟩, ⟨148, true, (111651/500000)⟩, ⟨248, true, (19519/125000)⟩, ⟨48, true, (207297/1000000)⟩, ⟨689, true, (168483/500000)⟩, ⟨156, true, (10507/31250)⟩, ⟨145, true, (154243/500000)⟩, ⟨389, true, (385649/1000000)⟩, ⟨139, true, (381733/1000000)⟩, ⟨137, true, (10507/31250)⟩, ⟨359, true, (80851/250000)⟩, ⟨247, true, (168867/500000)⟩, ⟨245, true, (76861/200000)⟩, ⟨56, true, (65767/200000)⟩, ⟨25, true, (77057/200000)⟩, ⟨17, true, (6337/62500)⟩, ⟨78, true, (12051/62500)⟩, ⟨279, true, (13713/100000)⟩, ⟨356, true, (34863/250000)⟩, ⟨27, true, (39857/200000)⟩, ⟨26, true, (126597/1000000)⟩, ⟨456, true, (39661/200000)⟩, ⟨368, true, (122801/1000000)⟩, ⟨179, true, (24941/200000)⟩, ⟨467, true, (75867/500000)⟩, ⟨357, true, (34351/250000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 34, 37, 38, 39, 41, 42, 44, 45, 46, 48, 49, 51, 52, 53, 54, 56, 58, 60, 61, 64, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [45, 15, 66], ⟨469, true, (343123/1000000)⟩⟩, ⟨.polynomial 84, [10, 45, 66], ⟨189, true, (98951/250000)⟩⟩, ⟨.polynomial 38, [19], ⟨13, true, (13779/125000)⟩⟩, ⟨.polynomial 39, [30], ⟨134, false, (345757/500000)⟩⟩, ⟨.polynomial 39, [5], ⟨145, false, (57209/100000)⟩⟩, ⟨.polynomial 40, [25], ⟨135, false, (432659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 90, 99, 46, 30, 29, 80], ⟨478, true, (116917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 21, 98, 48, 26, 95, 29], ⟨146, true, (102423/500000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (102423/500000)⟩, ⟨478, true, (116917/1000000)⟩, ⟨135, false, (432659/500000)⟩, ⟨145, false, (57209/100000)⟩, ⟨134, false, (345757/500000)⟩, ⟨13, true, (13779/125000)⟩, ⟨189, true, (98951/250000)⟩, ⟨469, true, (343123/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 22, 99, 49, 19, 40, 1], ⟨467, true, (153101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 48, 43, 103, 101, 38, 79], ⟨169, true, (50381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 53, 101, 104, 46, 40, 19], ⟨167, true, (151737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 21, 48, 104, 103, 81, 9], ⟨179, true, (125147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 54, 97, 99, 108, 31, 29], ⟨16, true, (101747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 12, 29, 100, 102, 93, 41], ⟨368, true, (31027/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 29, 52, 46, 103, 94, 42], ⟨378, true, (205973/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 40, 31, 29, 48, 89, 88], ⟨456, true, (102599/500000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (102599/500000)⟩, ⟨378, true, (205973/1000000)⟩, ⟨368, true, (31027/250000)⟩, ⟨16, true, (101747/1000000)⟩, ⟨179, true, (125147/1000000)⟩, ⟨167, true, (151737/1000000)⟩, ⟨169, true, (50381/250000)⟩, ⟨467, true, (153101/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 81, 54, 18, 49, 90, 89], ⟨457, true, (24793/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 95, 29, 114, 24, 113], ⟨26, true, (63729/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 10, 96, 30, 71, 39, 68], ⟨689, false, (576083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 45, 97, 58, 68, 14], ⟨456, false, (203607/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 91, 50, 66, 117, 55, 116], ⟨27, true, (25821/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [75, 11, 97, 99, 101, 43, 42], ⟨468, true, (119639/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 87, 97, 7, 26, 104], ⟨279, true, (137603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 11, 38, 95, 47, 41, 28], ⟨78, true, (98849/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (98849/500000)⟩, ⟨279, true, (137603/1000000)⟩, ⟨468, true, (119639/1000000)⟩, ⟨27, true, (25821/125000)⟩, ⟨456, false, (203607/500000)⟩, ⟨689, false, (576083/1000000)⟩, ⟨26, true, (63729/500000)⟩, ⟨457, true, (24793/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨78, true, (98849/500000)⟩, ⟨279, true, (137603/1000000)⟩, ⟨468, true, (119639/1000000)⟩, ⟨27, true, (25821/125000)⟩, ⟨456, false, (203607/500000)⟩, ⟨689, false, (576083/1000000)⟩, ⟨26, true, (63729/500000)⟩, ⟨457, true, (24793/200000)⟩, ⟨456, true, (102599/500000)⟩, ⟨378, true, (205973/1000000)⟩, ⟨368, true, (31027/250000)⟩, ⟨16, true, (101747/1000000)⟩, ⟨179, true, (125147/1000000)⟩, ⟨167, true, (151737/1000000)⟩, ⟨169, true, (50381/250000)⟩, ⟨467, true, (153101/1000000)⟩, ⟨146, true, (102423/500000)⟩, ⟨135, false, (432659/500000)⟩, ⟨134, false, (345757/500000)⟩, ⟨13, true, (13779/125000)⟩, ⟨349, true, (13243/31250)⟩, ⟨128, true, (344157/1000000)⟩, ⟨239, true, (326929/1000000)⟩, ⟨34, true, (35333/100000)⟩, ⟨168, true, (116121/1000000)⟩, ⟨178, true, (178099/1000000)⟩, ⟨578, true, (16307/125000)⟩, ⟨47, true, (11959/100000)⟩, ⟨346, true, (65353/500000)⟩, ⟨69, true, (192763/1000000)⟩, ⟨479, true, (98389/1000000)⟩, ⟨18, true, (139161/1000000)⟩, ⟨345, true, (67341/500000)⟩, ⟨248, true, (19519/125000)⟩, ⟨689, true, (168483/500000)⟩, ⟨359, true, (80851/250000)⟩, ⟨56, true, (65767/200000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 27, 28, 30, 32, 33, 34, 35, 36, 37, 39, 42, 44, 47, 49, 55, 58, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 12, 30, 63, 2, 24, 34], ⟨678, true, (76307/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 26, 27, 63, 37, 12, 83], ⟨67, true, (9029/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 58, 59, 1, 13, 33, 85], ⟨17, true, (12733/125000)⟩⟩, ⟨.polynomial 42, [6, 87, 78], ⟨25, true, (49071/125000)⟩⟩, ⟨.polynomial 46, [31, 88, 11], ⟨45, true, (67311/200000)⟩⟩, ⟨.polynomial 47, [89, 3, 65], ⟨56, true, (10327/31250)⟩⟩, ⟨.polynomial 50, [84, 82, 14], ⟨245, true, (195599/500000)⟩⟩, ⟨.polynomial 51, [85, 81, 22], ⟨247, true, (339101/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (339101/1000000)⟩, ⟨245, true, (195599/500000)⟩, ⟨56, true, (10327/31250)⟩, ⟨45, true, (67311/200000)⟩, ⟨25, true, (49071/125000)⟩, ⟨17, true, (12733/125000)⟩, ⟨67, true, (9029/62500)⟩, ⟨678, true, (76307/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 93, [36, 77, 24], ⟨134, true, (53569/125000)⟩⟩, ⟨.polynomial 54, [78, 77, 22], ⟨137, true, (337737/1000000)⟩⟩, ⟨.polynomial 55, [79, 20, 34], ⟨138, true, (333229/1000000)⟩⟩, ⟨.polynomial 56, [80, 78, 25], ⟨139, true, (96881/250000)⟩⟩, ⟨.polynomial 57, [21, 78, 68], ⟨389, true, (391973/1000000)⟩⟩, ⟨.polynomial 58, [20, 76, 75], ⟨145, true, (61993/200000)⟩⟩, ⟨.polynomial 59, [77, 44, 26], ⟨149, true, (39567/125000)⟩⟩, ⟨.polynomial 86, [30, 45, 72], ⟨469, true, (34449/100000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (34449/100000)⟩, ⟨149, true, (39567/125000)⟩, ⟨145, true, (61993/200000)⟩, ⟨389, true, (391973/1000000)⟩, ⟨139, true, (96881/250000)⟩, ⟨138, true, (333229/1000000)⟩, ⟨137, true, (337737/1000000)⟩, ⟨134, true, (53569/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [78, 76, 29], ⟨156, true, (337737/1000000)⟩⟩, ⟨.polynomial 87, [42, 29, 73], ⟨189, true, (198123/500000)⟩⟩, ⟨.polynomial 61, [17, 75, 74], ⟨689, true, (169307/500000)⟩⟩, ⟨.polynomial 62, [99, 96, 41, 52, 66], ⟨234, true, (33031/250000)⟩⟩, ⟨.polynomial 63, [52, 9, 91, 90, 38], ⟨358, true, (31647/200000)⟩⟩, ⟨.polynomial 64, [44, 86, 16, 92, 62], ⟨48, true, (20967/100000)⟩⟩, ⟨.polynomial 65, [2, 87, 15, 93, 63], ⟨248, true, (19881/125000)⟩⟩, ⟨.polynomial 7, [14, 88, 94, 9, 64], ⟨148, true, (224451/1000000)⟩⟩]
def state41 : List Endpoint := [⟨148, true, (224451/1000000)⟩, ⟨248, true, (19881/125000)⟩, ⟨48, true, (20967/100000)⟩, ⟨358, true, (31647/200000)⟩, ⟨234, true, (33031/250000)⟩, ⟨689, true, (169307/500000)⟩, ⟨189, true, (198123/500000)⟩, ⟨156, true, (337737/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 66, [95, 88, 44, 89, 65], ⟨489, true, (157059/1000000)⟩⟩, ⟨.polynomial 68, [95, 90, 4, 11, 68], ⟨345, true, (135497/1000000)⟩⟩, ⟨.polynomial 69, [5, 90, 61, 91, 67], ⟨589, true, (7319/50000)⟩⟩, ⟨.polynomial 9, [114, 12, 110, 106, 75], ⟨14, true, (70379/500000)⟩⟩, ⟨.polynomial 10, [115, 10, 111, 49, 76], ⟨18, true, (140519/1000000)⟩⟩, ⟨.polynomial 11, [48, 90, 112, 99, 75], ⟨15, true, (110233/1000000)⟩⟩, ⟨.polynomial 88, [108, 89, 106, 14, 34], ⟨269, true, (142393/1000000)⟩⟩, ⟨.polynomial 95, [34, 94, 28, 23, 80], ⟨47, true, (120937/1000000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (120937/1000000)⟩, ⟨269, true, (142393/1000000)⟩, ⟨15, true, (110233/1000000)⟩, ⟨18, true, (140519/1000000)⟩, ⟨14, true, (70379/500000)⟩, ⟨589, true, (7319/50000)⟩, ⟨345, true, (135497/1000000)⟩, ⟨489, true, (157059/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨47, true, (120937/1000000)⟩, ⟨269, true, (142393/1000000)⟩, ⟨15, true, (110233/1000000)⟩, ⟨18, true, (140519/1000000)⟩, ⟨14, true, (70379/500000)⟩, ⟨589, true, (7319/50000)⟩, ⟨345, true, (135497/1000000)⟩, ⟨489, true, (157059/1000000)⟩, ⟨148, true, (224451/1000000)⟩, ⟨248, true, (19881/125000)⟩, ⟨48, true, (20967/100000)⟩, ⟨358, true, (31647/200000)⟩, ⟨689, true, (169307/500000)⟩, ⟨156, true, (337737/1000000)⟩, ⟨145, true, (61993/200000)⟩, ⟨389, true, (391973/1000000)⟩, ⟨139, true, (96881/250000)⟩, ⟨137, true, (337737/1000000)⟩, ⟨247, true, (339101/1000000)⟩, ⟨245, true, (195599/500000)⟩, ⟨56, true, (10327/31250)⟩, ⟨25, true, (49071/125000)⟩, ⟨17, true, (12733/125000)⟩, ⟨678, true, (76307/500000)⟩, ⟨78, true, (98849/500000)⟩, ⟨279, true, (137603/1000000)⟩, ⟨27, true, (25821/125000)⟩, ⟨26, true, (63729/500000)⟩, ⟨457, true, (24793/200000)⟩, ⟨368, true, (31027/250000)⟩, ⟨179, true, (125147/1000000)⟩, ⟨467, true, (153101/1000000)⟩, ⟨146, true, (102423/500000)⟩, ⟨135, false, (432659/500000)⟩, ⟨13, true, (13779/125000)⟩, ⟨69, true, (192763/1000000)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 35, 38, 39, 42, 44, 47, 48, 49, 51, 61, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 70, [77, 56, 25, 7, 47], ⟨479, true, (3939/40000)⟩⟩, ⟨.polynomial 89, [10, 36, 8, 28, 78, 83, 48], ⟨46, true, (131697/1000000)⟩⟩, ⟨.polynomial 72, [14, 21, 7, 80, 61, 11, 52], ⟨568, true, (217691/1000000)⟩⟩, ⟨.polynomial 73, [73, 30, 5, 84, 37, 79, 56], ⟨126, true, (62271/500000)⟩⟩, ⟨.polynomial 74, [69, 85, 15, 82, 75, 80, 45], ⟨268, true, (5231/50000)⟩⟩, ⟨.polynomial 75, [25, 21, 64, 39, 44, 74, 38], ⟨69, true, (196023/1000000)⟩⟩, ⟨.polynomial 76, [15, 73, 13, 87, 83, 35, 53], ⟨346, true, (132051/1000000)⟩⟩, ⟨.polynomial 77, [16, 65, 14, 82, 80, 35, 57], ⟨578, true, (65969/500000)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (65969/500000)⟩, ⟨346, true, (132051/1000000)⟩, ⟨69, true, (196023/1000000)⟩, ⟨268, true, (5231/50000)⟩, ⟨126, true, (62271/500000)⟩, ⟨568, true, (217691/1000000)⟩, ⟨46, true, (131697/1000000)⟩, ⟨479, true, (3939/40000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [73, 25, 19, 71, 79, 70, 49], ⟨178, true, (179001/1000000)⟩⟩, ⟨.polynomial 79, [79, 91, 11, 38, 43, 6, 62], ⟨168, true, (58419/500000)⟩⟩, ⟨.polynomial 90, [96, 40, 12, 76, 44, 68, 43], ⟨79, true, (3877/31250)⟩⟩, ⟨.polynomial 80, [38, 9, 89], ⟨24, true, (70431/200000)⟩⟩, ⟨.polynomial 81, [97, 10, 5], ⟨34, true, (89187/250000)⟩⟩, ⟨.polynomial 91, [37, 2, 69], ⟨89, true, (207381/500000)⟩⟩, ⟨.polynomial 29, [95, 15, 81], ⟨239, true, (328393/1000000)⟩⟩, ⟨.polynomial 82, [11, 10, 5], ⟨128, true, (173/500)⟩⟩]
def state44 : List Endpoint := [⟨128, true, (173/500)⟩, ⟨239, true, (328393/1000000)⟩, ⟨89, true, (207381/500000)⟩, ⟨34, true, (89187/250000)⟩, ⟨24, true, (70431/200000)⟩, ⟨79, true, (3877/31250)⟩, ⟨168, true, (58419/500000)⟩, ⟨178, true, (179001/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 33, [90, 11, 39], ⟨278, true, (175117/500000)⟩⟩, ⟨.polynomial 94, [10, 86, 49], ⟨134, true, (429897/1000000)⟩⟩, ⟨.polynomial 83, [90, 84, 17], ⟨349, true, (211931/500000)⟩⟩, ⟨.polynomial 92, [50, 18, 76], ⟨469, true, (5384/15625)⟩⟩, ⟨.polynomial 84, [11, 50, 76], ⟨189, true, (99287/250000)⟩⟩, ⟨.polynomial 38, [23], ⟨13, true, (110233/1000000)⟩⟩, ⟨.polynomial 39, [36], ⟨134, false, (138007/200000)⟩⟩, ⟨.polynomial 39, [5], ⟨145, false, (570103/1000000)⟩⟩]
def state45 : List Endpoint := [⟨145, false, (570103/1000000)⟩, ⟨134, false, (138007/200000)⟩, ⟨13, true, (110233/1000000)⟩, ⟨189, true, (99287/250000)⟩, ⟨469, true, (5384/15625)⟩, ⟨349, true, (211931/500000)⟩, ⟨134, true, (429897/1000000)⟩, ⟨278, true, (175117/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [30], ⟨135, false, (864503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 100, 109, 51, 35, 34, 90], ⟨478, true, (117627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 21, 108, 53, 30, 105, 34], ⟨146, true, (102639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 22, 109, 54, 27, 45, 1], ⟨467, true, (30807/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 65, 48, 113, 111, 44, 89], ⟨169, true, (204249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 58, 111, 114, 51, 46, 20], ⟨167, true, (152447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 22, 54, 114, 113, 91, 9], ⟨179, true, (12529/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [71, 3, 105, 109, 118, 35, 53], ⟨16, true, (5091/50000)⟩⟩]
def state46 : List Endpoint := [⟨16, true, (5091/50000)⟩, ⟨179, true, (12529/100000)⟩, ⟨167, true, (152447/1000000)⟩, ⟨169, true, (204249/1000000)⟩, ⟨467, true, (30807/200000)⟩, ⟨146, true, (102639/500000)⟩, ⟨478, true, (117627/1000000)⟩, ⟨135, false, (864503/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 12, 33, 110, 112, 103, 47], ⟨368, true, (124781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 32, 58, 51, 113, 104, 48], ⟨378, true, (208881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 46, 35, 29, 53, 99, 98], ⟨456, true, (41683/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 91, 60, 18, 54, 100, 99], ⟨457, true, (62349/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 105, 29, 124, 24, 123], ⟨26, true, (127927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 10, 106, 30, 82, 44, 79], ⟨689, false, (575837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 51, 107, 75, 79, 14], ⟨456, false, (101399/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 101, 56, 77, 127, 60, 126], ⟨27, true, (13127/62500)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (13127/62500)⟩, ⟨456, false, (101399/250000)⟩, ⟨689, false, (575837/1000000)⟩, ⟨26, true, (127927/1000000)⟩, ⟨457, true, (62349/500000)⟩, ⟨456, true, (41683/200000)⟩, ⟨378, true, (208881/1000000)⟩, ⟨368, true, (124781/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨27, true, (13127/62500)⟩, ⟨456, false, (101399/250000)⟩, ⟨689, false, (575837/1000000)⟩, ⟨26, true, (127927/1000000)⟩, ⟨457, true, (62349/500000)⟩, ⟨456, true, (41683/200000)⟩, ⟨378, true, (208881/1000000)⟩, ⟨368, true, (124781/1000000)⟩, ⟨16, true, (5091/50000)⟩, ⟨179, true, (12529/100000)⟩, ⟨167, true, (152447/1000000)⟩, ⟨169, true, (204249/1000000)⟩, ⟨467, true, (30807/200000)⟩, ⟨146, true, (102639/500000)⟩, ⟨135, false, (864503/1000000)⟩, ⟨134, false, (138007/200000)⟩, ⟨13, true, (110233/1000000)⟩, ⟨349, true, (211931/500000)⟩, ⟨128, true, (173/500)⟩, ⟨239, true, (328393/1000000)⟩, ⟨89, true, (207381/500000)⟩, ⟨34, true, (89187/250000)⟩, ⟨168, true, (58419/500000)⟩, ⟨178, true, (179001/1000000)⟩, ⟨578, true, (65969/500000)⟩, ⟨346, true, (132051/1000000)⟩, ⟨69, true, (196023/1000000)⟩, ⟨479, true, (3939/40000)⟩, ⟨47, true, (120937/1000000)⟩, ⟨18, true, (140519/1000000)⟩, ⟨345, true, (135497/1000000)⟩, ⟨489, true, (157059/1000000)⟩, ⟨148, true, (224451/1000000)⟩, ⟨248, true, (19881/125000)⟩, ⟨48, true, (20967/100000)⟩, ⟨689, true, (169307/500000)⟩, ⟨56, true, (10327/31250)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 39, 40, 43, 46, 47, 48, 49, 50, 52, 60, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [46, 11, 67, 69, 71, 32, 31], ⟨468, true, (59899/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [46, 57, 67, 7, 20, 74], ⟨279, true, (689/5000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [46, 11, 29, 65, 36, 31, 22], ⟨78, true, (39991/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 12, 30, 66, 2, 25, 38], ⟨678, true, (153361/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 27, 28, 66, 40, 12, 86], ⟨67, true, (36273/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 61, 62, 1, 13, 34, 88], ⟨17, true, (51049/500000)⟩⟩, ⟨.polynomial 42, [6, 90, 81], ⟨25, true, (6188/15625)⟩⟩, ⟨.polynomial 46, [35, 91, 11], ⟨45, true, (67727/200000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (67727/200000)⟩, ⟨25, true, (6188/15625)⟩, ⟨17, true, (51049/500000)⟩, ⟨67, true, (36273/250000)⟩, ⟨678, true, (153361/1000000)⟩, ⟨78, true, (39991/200000)⟩, ⟨279, true, (689/5000)⟩, ⟨468, true, (59899/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [92, 3, 68], ⟨56, true, (82773/250000)⟩⟩, ⟨.polynomial 50, [87, 85, 14], ⟨245, true, (78883/200000)⟩⟩, ⟨.polynomial 51, [88, 84, 22], ⟨247, true, (68007/200000)⟩⟩, ⟨.polynomial 93, [36, 80, 24], ⟨134, true, (430329/1000000)⟩⟩, ⟨.polynomial 54, [81, 80, 22], ⟨137, true, (338447/1000000)⟩⟩, ⟨.polynomial 55, [82, 20, 35], ⟨138, true, (334619/1000000)⟩⟩, ⟨.polynomial 56, [83, 81, 25], ⟨139, true, (390249/1000000)⟩⟩, ⟨.polynomial 57, [21, 81, 71], ⟨389, true, (394881/1000000)⟩⟩]
def state49 : List Endpoint := [⟨389, true, (394881/1000000)⟩, ⟨139, true, (390249/1000000)⟩, ⟨138, true, (334619/1000000)⟩, ⟨137, true, (338447/1000000)⟩, ⟨134, true, (430329/1000000)⟩, ⟨247, true, (68007/200000)⟩, ⟨245, true, (78883/200000)⟩, ⟨56, true, (82773/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [20, 79, 78], ⟨145, true, (155349/500000)⟩⟩, ⟨.polynomial 59, [80, 44, 26], ⟨149, true, (63353/200000)⟩⟩, ⟨.polynomial 86, [30, 45, 75], ⟨469, true, (34551/100000)⟩⟩, ⟨.polynomial 60, [81, 79, 29], ⟨156, true, (338447/1000000)⟩⟩, ⟨.polynomial 87, [43, 29, 76], ⟨189, true, (397291/1000000)⟩⟩, ⟨.polynomial 61, [17, 78, 77], ⟨689, true, (339361/1000000)⟩⟩, ⟨.polynomial 62, [102, 99, 41, 55, 69], ⟨234, true, (4171/31250)⟩⟩, ⟨.polynomial 63, [53, 9, 94, 93, 38], ⟨358, true, (159241/1000000)⟩⟩]
def state50 : List Endpoint := [⟨358, true, (159241/1000000)⟩, ⟨234, true, (4171/31250)⟩, ⟨689, true, (339361/1000000)⟩, ⟨189, true, (397291/1000000)⟩, ⟨156, true, (338447/1000000)⟩, ⟨469, true, (34551/100000)⟩, ⟨149, true, (63353/200000)⟩, ⟨145, true, (155349/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [45, 89, 16, 95, 65], ⟨48, true, (211341/1000000)⟩⟩, ⟨.polynomial 65, [2, 90, 15, 96, 66], ⟨248, true, (40109/250000)⟩⟩, ⟨.polynomial 7, [14, 91, 97, 9, 67], ⟨148, true, (112607/500000)⟩⟩, ⟨.polynomial 66, [98, 91, 44, 92, 68], ⟨489, true, (31417/200000)⟩⟩, ⟨.polynomial 68, [98, 93, 4, 11, 71], ⟨345, true, (17001/125000)⟩⟩, ⟨.polynomial 69, [5, 93, 66, 94, 70], ⟨589, true, (73343/500000)⟩⟩, ⟨.polynomial 9, [117, 12, 113, 109, 78], ⟨14, true, (70401/500000)⟩⟩, ⟨.polynomial 10, [118, 10, 114, 49, 79], ⟨18, true, (141067/1000000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (141067/1000000)⟩, ⟨14, true, (70401/500000)⟩, ⟨589, true, (73343/500000)⟩, ⟨345, true, (17001/125000)⟩, ⟨489, true, (31417/200000)⟩, ⟨148, true, (112607/500000)⟩, ⟨248, true, (40109/250000)⟩, ⟨48, true, (211341/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨18, true, (141067/1000000)⟩, ⟨14, true, (70401/500000)⟩, ⟨589, true, (73343/500000)⟩, ⟨345, true, (17001/125000)⟩, ⟨489, true, (31417/200000)⟩, ⟨148, true, (112607/500000)⟩, ⟨248, true, (40109/250000)⟩, ⟨48, true, (211341/1000000)⟩, ⟨358, true, (159241/1000000)⟩, ⟨689, true, (339361/1000000)⟩, ⟨156, true, (338447/1000000)⟩, ⟨469, true, (34551/100000)⟩, ⟨145, true, (155349/500000)⟩, ⟨389, true, (394881/1000000)⟩, ⟨139, true, (390249/1000000)⟩, ⟨137, true, (338447/1000000)⟩, ⟨247, true, (68007/200000)⟩, ⟨245, true, (78883/200000)⟩, ⟨56, true, (82773/250000)⟩, ⟨25, true, (6188/15625)⟩, ⟨17, true, (51049/500000)⟩, ⟨678, true, (153361/1000000)⟩, ⟨78, true, (39991/200000)⟩, ⟨279, true, (689/5000)⟩, ⟨27, true, (13127/62500)⟩, ⟨456, false, (101399/250000)⟩, ⟨26, true, (127927/1000000)⟩, ⟨457, true, (62349/500000)⟩, ⟨368, true, (124781/1000000)⟩, ⟨16, true, (5091/50000)⟩, ⟨179, true, (12529/100000)⟩, ⟨467, true, (30807/200000)⟩, ⟨146, true, (102639/500000)⟩, ⟨135, false, (864503/1000000)⟩, ⟨13, true, (110233/1000000)⟩, ⟨69, true, (196023/1000000)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 19, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 35, 36, 39, 40, 41, 44, 45, 46, 48, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 11, [34, 60, 82, 69, 45], ⟨15, true, (55117/500000)⟩⟩, ⟨.polynomial 88, [78, 59, 76, 12, 26], ⟨269, true, (28639/200000)⟩⟩, ⟨.polynomial 95, [26, 64, 22, 18, 50], ⟨47, true, (24411/200000)⟩⟩, ⟨.polynomial 70, [79, 58, 26, 7, 49], ⟨479, true, (49257/500000)⟩⟩, ⟨.polynomial 89, [10, 39, 8, 30, 80, 85, 50], ⟨46, true, (132689/1000000)⟩⟩, ⟨.polynomial 96, [65, 89, 19, 23, 41, 34, 38], ⟨69, true, (98777/500000)⟩⟩, ⟨.polynomial 72, [15, 23, 8, 83, 64, 12, 55], ⟨568, true, (54937/250000)⟩⟩, ⟨.polynomial 73, [76, 33, 6, 87, 41, 82, 59], ⟨126, true, (62457/500000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (62457/500000)⟩, ⟨568, true, (54937/250000)⟩, ⟨69, true, (98777/500000)⟩, ⟨46, true, (132689/1000000)⟩, ⟨479, true, (49257/500000)⟩, ⟨47, true, (24411/200000)⟩, ⟨269, true, (28639/200000)⟩, ⟨15, true, (55117/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [72, 88, 16, 85, 78, 83, 48], ⟨268, true, (52463/500000)⟩⟩, ⟨.polynomial 76, [15, 75, 13, 89, 85, 37, 55], ⟨346, true, (26547/200000)⟩⟩, ⟨.polynomial 77, [16, 67, 14, 84, 82, 37, 59], ⟨578, true, (132669/1000000)⟩⟩, ⟨.polynomial 78, [75, 26, 19, 73, 81, 72, 51], ⟨178, true, (89761/500000)⟩⟩, ⟨.polynomial 79, [81, 93, 11, 40, 46, 5, 64], ⟨168, true, (58591/500000)⟩⟩, ⟨.polynomial 90, [98, 43, 12, 78, 47, 70, 46], ⟨79, true, (15537/125000)⟩⟩, ⟨.polynomial 80, [40, 9, 91], ⟨24, true, (22101/62500)⟩⟩, ⟨.polynomial 81, [99, 10, 5], ⟨34, true, (44803/125000)⟩⟩]
def state53 : List Endpoint := [⟨34, true, (44803/125000)⟩, ⟨24, true, (22101/62500)⟩, ⟨79, true, (15537/125000)⟩, ⟨168, true, (58591/500000)⟩, ⟨178, true, (89761/500000)⟩, ⟨578, true, (132669/1000000)⟩, ⟨346, true, (26547/200000)⟩, ⟨268, true, (52463/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [38, 2, 71], ⟨89, true, (417251/1000000)⟩⟩, ⟨.polynomial 29, [97, 15, 83], ⟨239, true, (65839/200000)⟩⟩, ⟨.polynomial 82, [10, 9, 5], ⟨128, true, (173511/500000)⟩⟩, ⟨.polynomial 33, [92, 10, 40], ⟨278, true, (351287/1000000)⟩⟩, ⟨.polynomial 94, [10, 88, 52], ⟨134, true, (431013/1000000)⟩⟩, ⟨.polynomial 83, [92, 86, 17], ⟨349, true, (423901/1000000)⟩⟩, ⟨.polynomial 92, [53, 18, 78], ⟨469, true, (345549/1000000)⟩⟩, ⟨.polynomial 84, [11, 53, 78], ⟨189, true, (99453/250000)⟩⟩]
def state54 : List Endpoint := [⟨189, true, (99453/250000)⟩, ⟨469, true, (345549/1000000)⟩, ⟨349, true, (423901/1000000)⟩, ⟨134, true, (431013/1000000)⟩, ⟨278, true, (351287/1000000)⟩, ⟨128, true, (173511/500000)⟩, ⟨239, true, (65839/200000)⟩, ⟨89, true, (417251/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [23], ⟨13, true, (55117/500000)⟩⟩, ⟨.polynomial 39, [37], ⟨134, false, (344651/500000)⟩⟩, ⟨.polynomial 39, [5], ⟨145, false, (568987/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨135, false, (107999/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 102, 111, 52, 35, 34, 92], ⟨478, true, (118039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 20, 110, 55, 30, 107, 34], ⟨146, true, (205543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 21, 111, 56, 27, 46, 1], ⟨467, true, (77331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 68, 49, 115, 113, 45, 91], ⟨169, true, (51373/250000)⟩⟩]
def state55 : List Endpoint := [⟨169, true, (51373/250000)⟩, ⟨467, true, (77331/500000)⟩, ⟨146, true, (205543/1000000)⟩, ⟨478, true, (118039/1000000)⟩, ⟨135, false, (107999/125000)⟩, ⟨145, false, (568987/1000000)⟩, ⟨134, false, (344651/500000)⟩, ⟨13, true, (55117/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 60, 113, 116, 52, 47, 20], ⟨167, true, (38201/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 22, 55, 116, 115, 93, 9], ⟨179, true, (1567/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [73, 3, 107, 111, 120, 35, 54], ⟨16, true, (101863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [84, 12, 33, 112, 114, 105, 48], ⟨368, true, (12509/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [85, 32, 59, 52, 115, 106, 49], ⟨378, true, (21033/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 46, 35, 28, 54, 101, 100], ⟨456, true, (209917/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 93, 61, 18, 55, 102, 101], ⟨457, true, (1563/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 107, 29, 126, 24, 125], ⟨26, true, (64081/500000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (64081/500000)⟩, ⟨457, true, (1563/12500)⟩, ⟨456, true, (209917/1000000)⟩, ⟨378, true, (21033/100000)⟩, ⟨368, true, (12509/100000)⟩, ⟨16, true, (101863/1000000)⟩, ⟨179, true, (1567/12500)⟩, ⟨167, true, (38201/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨26, true, (64081/500000)⟩, ⟨457, true, (1563/12500)⟩, ⟨456, true, (209917/1000000)⟩, ⟨378, true, (21033/100000)⟩, ⟨368, true, (12509/100000)⟩, ⟨16, true, (101863/1000000)⟩, ⟨179, true, (1567/12500)⟩, ⟨167, true, (38201/250000)⟩, ⟨169, true, (51373/250000)⟩, ⟨467, true, (77331/500000)⟩, ⟨146, true, (205543/1000000)⟩, ⟨135, false, (107999/125000)⟩, ⟨145, false, (568987/1000000)⟩, ⟨134, false, (344651/500000)⟩, ⟨13, true, (55117/500000)⟩, ⟨349, true, (423901/1000000)⟩, ⟨128, true, (173511/500000)⟩, ⟨239, true, (65839/200000)⟩, ⟨89, true, (417251/1000000)⟩, ⟨34, true, (44803/125000)⟩, ⟨168, true, (58591/500000)⟩, ⟨178, true, (89761/500000)⟩, ⟨578, true, (132669/1000000)⟩, ⟨346, true, (26547/200000)⟩, ⟨69, true, (98777/500000)⟩, ⟨479, true, (49257/500000)⟩, ⟨47, true, (24411/200000)⟩, ⟨15, true, (55117/500000)⟩, ⟨18, true, (141067/1000000)⟩, ⟨345, true, (17001/125000)⟩, ⟨489, true, (31417/200000)⟩, ⟨148, true, (112607/500000)⟩, ⟨248, true, (40109/250000)⟩, ⟨48, true, (211341/1000000)⟩, ⟨689, true, (339361/1000000)⟩, ⟨156, true, (338447/1000000)⟩, ⟨137, true, (338447/1000000)⟩, ⟨56, true, (82773/250000)⟩, ⟨25, true, (6188/15625)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 21, 22, 23, 24, 27, 28, 29, 30, 34, 36, 37, 39, 40, 43, 44, 45, 46, 47, 49, 50, 55, 58, 59, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 10, 71, 23, 47, 30, 44], ⟨689, false, (575713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 36, 72, 41, 44, 13], ⟨456, false, (404723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 66, 38, 43, 92, 40, 91], ⟨27, true, (42341/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 11, 72, 74, 76, 34, 33], ⟨468, true, (59953/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [51, 62, 72, 7, 21, 79], ⟨279, true, (34477/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 11, 30, 70, 38, 33, 23], ⟨78, true, (201071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 12, 31, 71, 2, 26, 40], ⟨678, true, (153719/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 28, 29, 71, 44, 12, 91], ⟨67, true, (145389/1000000)⟩⟩]
def state57 : List Endpoint := [⟨67, true, (145389/1000000)⟩, ⟨678, true, (153719/1000000)⟩, ⟨78, true, (201071/1000000)⟩, ⟨279, true, (34477/250000)⟩, ⟨468, true, (59953/500000)⟩, ⟨27, true, (42341/200000)⟩, ⟨456, false, (404723/1000000)⟩, ⟨689, false, (575713/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 66, 67, 1, 13, 36, 93], ⟨17, true, (25549/250000)⟩⟩, ⟨.polynomial 42, [6, 95, 86], ⟨25, true, (79541/200000)⟩⟩, ⟨.polynomial 46, [36, 96, 11], ⟨45, true, (68019/200000)⟩⟩, ⟨.polynomial 47, [97, 3, 73], ⟨56, true, (331389/1000000)⟩⟩, ⟨.polynomial 50, [92, 90, 14], ⟨245, true, (395917/1000000)⟩⟩, ⟨.polynomial 51, [93, 89, 22], ⟨247, true, (170331/500000)⟩⟩, ⟨.polynomial 93, [37, 85, 24], ⟨134, true, (215639/500000)⟩⟩, ⟨.polynomial 54, [86, 85, 22], ⟨137, true, (84701/250000)⟩⟩]
def state58 : List Endpoint := [⟨137, true, (84701/250000)⟩, ⟨134, true, (215639/500000)⟩, ⟨247, true, (170331/500000)⟩, ⟨245, true, (395917/1000000)⟩, ⟨56, true, (331389/1000000)⟩, ⟨45, true, (68019/200000)⟩, ⟨25, true, (79541/200000)⟩, ⟨17, true, (25549/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [87, 20, 36], ⟨138, true, (41909/125000)⟩⟩, ⟨.polynomial 56, [88, 86, 25], ⟨139, true, (97873/250000)⟩⟩, ⟨.polynomial 57, [21, 86, 76], ⟨389, true, (39633/100000)⟩⟩, ⟨.polynomial 58, [20, 84, 83], ⟨145, true, (972/3125)⟩⟩, ⟨.polynomial 59, [85, 45, 26], ⟨149, true, (158437/500000)⟩⟩, ⟨.polynomial 86, [30, 46, 80], ⟨469, true, (5409/15625)⟩⟩, ⟨.polynomial 60, [86, 84, 29], ⟨156, true, (84701/250000)⟩⟩, ⟨.polynomial 87, [44, 29, 81], ⟨189, true, (198941/500000)⟩⟩]
def state59 : List Endpoint := [⟨189, true, (198941/500000)⟩, ⟨156, true, (84701/250000)⟩, ⟨469, true, (5409/15625)⟩, ⟨149, true, (158437/500000)⟩, ⟨145, true, (972/3125)⟩, ⟨389, true, (39633/100000)⟩, ⟨139, true, (97873/250000)⟩, ⟨138, true, (41909/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [17, 83, 82], ⟨689, true, (339719/1000000)⟩⟩, ⟨.polynomial 62, [107, 104, 42, 57, 74], ⟨234, true, (6707/50000)⟩⟩, ⟨.polynomial 63, [55, 9, 99, 98, 39], ⟨358, true, (159787/1000000)⟩⟩, ⟨.polynomial 64, [46, 94, 16, 100, 70], ⟨48, true, (106147/500000)⟩⟩, ⟨.polynomial 65, [2, 95, 15, 101, 71], ⟨248, true, (32219/200000)⟩⟩, ⟨.polynomial 7, [14, 96, 102, 9, 72], ⟨148, true, (112803/500000)⟩⟩, ⟨.polynomial 66, [103, 96, 45, 97, 73], ⟨489, true, (157097/1000000)⟩⟩, ⟨.polynomial 68, [103, 98, 4, 11, 76], ⟨345, true, (34069/250000)⟩⟩]
def state60 : List Endpoint := [⟨345, true, (34069/250000)⟩, ⟨489, true, (157097/1000000)⟩, ⟨148, true, (112803/500000)⟩, ⟨248, true, (32219/200000)⟩, ⟨48, true, (106147/500000)⟩, ⟨358, true, (159787/1000000)⟩, ⟨234, true, (6707/50000)⟩, ⟨689, true, (339719/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨345, true, (34069/250000)⟩, ⟨489, true, (157097/1000000)⟩, ⟨148, true, (112803/500000)⟩, ⟨248, true, (32219/200000)⟩, ⟨48, true, (106147/500000)⟩, ⟨358, true, (159787/1000000)⟩, ⟨689, true, (339719/1000000)⟩, ⟨189, true, (198941/500000)⟩, ⟨156, true, (84701/250000)⟩, ⟨469, true, (5409/15625)⟩, ⟨149, true, (158437/500000)⟩, ⟨145, true, (972/3125)⟩, ⟨389, true, (39633/100000)⟩, ⟨139, true, (97873/250000)⟩, ⟨137, true, (84701/250000)⟩, ⟨247, true, (170331/500000)⟩, ⟨245, true, (395917/1000000)⟩, ⟨56, true, (331389/1000000)⟩, ⟨25, true, (79541/200000)⟩, ⟨17, true, (25549/250000)⟩, ⟨678, true, (153719/1000000)⟩, ⟨78, true, (201071/1000000)⟩, ⟨279, true, (34477/250000)⟩, ⟨27, true, (42341/200000)⟩, ⟨456, false, (404723/1000000)⟩, ⟨26, true, (64081/500000)⟩, ⟨457, true, (1563/12500)⟩, ⟨368, true, (12509/100000)⟩, ⟨16, true, (101863/1000000)⟩, ⟨179, true, (1567/12500)⟩, ⟨467, true, (77331/500000)⟩, ⟨146, true, (205543/1000000)⟩, ⟨135, false, (107999/125000)⟩, ⟨13, true, (55117/500000)⟩, ⟨128, true, (173511/500000)⟩, ⟨69, true, (98777/500000)⟩, ⟨15, true, (55117/500000)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 33, 36, 37, 38, 41, 42, 43, 46, 48, 56, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [5, 64, 37, 65, 41], ⟨589, true, (36713/250000)⟩⟩, ⟨.polynomial 9, [88, 11, 84, 80, 49], ⟨14, true, (70411/500000)⟩⟩, ⟨.polynomial 10, [89, 9, 85, 36, 50], ⟨18, true, (141373/1000000)⟩⟩, ⟨.polynomial 88, [81, 62, 79, 12, 27], ⟨269, true, (143657/1000000)⟩⟩, ⟨.polynomial 95, [27, 67, 23, 19, 53], ⟨47, true, (1916/15625)⟩⟩, ⟨.polynomial 70, [82, 61, 27, 6, 52], ⟨479, true, (12317/125000)⟩⟩, ⟨.polynomial 89, [9, 41, 7, 31, 83, 88, 53], ⟨46, true, (66581/500000)⟩⟩, ⟨.polynomial 96, [68, 92, 20, 24, 44, 35, 39], ⟨69, true, (99149/500000)⟩⟩]
def state61 : List Endpoint := [⟨69, true, (99149/500000)⟩, ⟨46, true, (66581/500000)⟩, ⟨479, true, (12317/125000)⟩, ⟨47, true, (1916/15625)⟩, ⟨269, true, (143657/1000000)⟩, ⟨18, true, (141373/1000000)⟩, ⟨14, true, (70411/500000)⟩, ⟨589, true, (36713/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [14, 24, 7, 86, 67, 11, 58], ⟨568, true, (2759/12500)⟩⟩, ⟨.polynomial 73, [79, 34, 45, 90, 42, 85, 62], ⟨126, true, (1251/10000)⟩⟩, ⟨.polynomial 74, [75, 91, 15, 88, 81, 86, 51], ⟨268, true, (26273/250000)⟩⟩, ⟨.polynomial 76, [14, 78, 12, 92, 88, 38, 58], ⟨346, true, (33263/250000)⟩⟩, ⟨.polynomial 77, [15, 70, 13, 87, 85, 38, 62], ⟨578, true, (33253/250000)⟩⟩, ⟨.polynomial 78, [78, 27, 18, 76, 84, 75, 54], ⟨178, true, (179797/1000000)⟩⟩, ⟨.polynomial 79, [84, 96, 50, 41, 47, 5, 67], ⟨168, true, (3667/31250)⟩⟩, ⟨.polynomial 90, [101, 44, 51, 81, 48, 73, 47], ⟨79, true, (62213/500000)⟩⟩]
def state62 : List Endpoint := [⟨79, true, (62213/500000)⟩, ⟨168, true, (3667/31250)⟩, ⟨178, true, (179797/1000000)⟩, ⟨578, true, (33253/250000)⟩, ⟨346, true, (33263/250000)⟩, ⟨268, true, (26273/250000)⟩, ⟨126, true, (1251/10000)⟩, ⟨568, true, (2759/12500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 80, [41, 9, 94], ⟨24, true, (88581/250000)⟩⟩, ⟨.polynomial 81, [102, 10, 5], ⟨34, true, (179607/500000)⟩⟩, ⟨.polynomial 91, [39, 2, 74], ⟨89, true, (418497/1000000)⟩⟩, ⟨.polynomial 29, [100, 15, 86], ⟨239, true, (329657/1000000)⟩⟩, ⟨.polynomial 82, [10, 9, 5], ⟨128, true, (21721/62500)⟩⟩, ⟨.polynomial 33, [95, 10, 41], ⟨278, true, (351811/1000000)⟩⟩, ⟨.polynomial 94, [10, 91, 53], ⟨134, true, (86319/200000)⟩⟩, ⟨.polynomial 83, [95, 89, 17], ⟨349, true, (423923/1000000)⟩⟩]
def state63 : List Endpoint := [⟨349, true, (423923/1000000)⟩, ⟨134, true, (86319/200000)⟩, ⟨278, true, (351811/1000000)⟩, ⟨128, true, (21721/62500)⟩, ⟨239, true, (329657/1000000)⟩, ⟨89, true, (418497/1000000)⟩, ⟨34, true, (179607/500000)⟩, ⟨24, true, (88581/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [54, 18, 81], ⟨469, true, (173099/500000)⟩⟩, ⟨.polynomial 84, [11, 54, 81], ⟨189, true, (398157/1000000)⟩⟩, ⟨.polynomial 39, [37], ⟨134, false, (2153/3125)⟩⟩, ⟨.polynomial 39, [4], ⟨145, false, (113681/200000)⟩⟩, ⟨.polynomial 40, [28], ⟨135, false, (215931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 104, 113, 52, 33, 32, 94], ⟨478, true, (7391/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 19, 112, 55, 28, 109, 32], ⟨146, true, (205677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 20, 113, 56, 26, 46, 1], ⟨467, true, (155011/1000000)⟩⟩]
def state64 : List Endpoint := [⟨467, true, (155011/1000000)⟩, ⟨146, true, (205677/1000000)⟩, ⟨478, true, (7391/62500)⟩, ⟨135, false, (215931/250000)⟩, ⟨145, false, (113681/200000)⟩, ⟨134, false, (2153/3125)⟩, ⟨189, true, (398157/1000000)⟩, ⟨469, true, (173099/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 70, 49, 117, 115, 45, 93], ⟨169, true, (206063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 60, 115, 118, 52, 47, 19], ⟨167, true, (152973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 21, 55, 118, 117, 95, 8], ⟨179, true, (125397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [75, 3, 109, 113, 122, 33, 54], ⟨16, true, (50941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 11, 32, 114, 116, 107, 48], ⟨368, true, (31311/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 31, 59, 52, 117, 108, 49], ⟨378, true, (211111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [85, 44, 34, 27, 54, 103, 102], ⟨456, true, (3291/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [86, 95, 61, 17, 55, 104, 103], ⟨457, true, (313/2500)⟩⟩]
def state65 : List Endpoint := [⟨457, true, (313/2500)⟩, ⟨456, true, (3291/15625)⟩, ⟨378, true, (211111/1000000)⟩, ⟨368, true, (31311/250000)⟩, ⟨16, true, (50941/500000)⟩, ⟨179, true, (125397/1000000)⟩, ⟨167, true, (152973/1000000)⟩, ⟨169, true, (206063/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨457, true, (313/2500)⟩, ⟨456, true, (3291/15625)⟩, ⟨378, true, (211111/1000000)⟩, ⟨368, true, (31311/250000)⟩, ⟨16, true, (50941/500000)⟩, ⟨179, true, (125397/1000000)⟩, ⟨167, true, (152973/1000000)⟩, ⟨169, true, (206063/1000000)⟩, ⟨467, true, (155011/1000000)⟩, ⟨146, true, (205677/1000000)⟩, ⟨135, false, (215931/250000)⟩, ⟨145, false, (113681/200000)⟩, ⟨134, false, (2153/3125)⟩, ⟨349, true, (423923/1000000)⟩, ⟨128, true, (21721/62500)⟩, ⟨239, true, (329657/1000000)⟩, ⟨89, true, (418497/1000000)⟩, ⟨34, true, (179607/500000)⟩, ⟨24, true, (88581/250000)⟩, ⟨168, true, (3667/31250)⟩, ⟨178, true, (179797/1000000)⟩, ⟨578, true, (33253/250000)⟩, ⟨346, true, (33263/250000)⟩, ⟨69, true, (99149/500000)⟩, ⟨479, true, (12317/125000)⟩, ⟨47, true, (1916/15625)⟩, ⟨18, true, (141373/1000000)⟩, ⟨345, true, (34069/250000)⟩, ⟨489, true, (157097/1000000)⟩, ⟨148, true, (112803/500000)⟩, ⟨248, true, (32219/200000)⟩, ⟨48, true, (106147/500000)⟩, ⟨689, true, (339719/1000000)⟩, ⟨156, true, (84701/250000)⟩, ⟨137, true, (84701/250000)⟩, ⟨56, true, (331389/1000000)⟩, ⟨25, true, (79541/200000)⟩, ⟨13, true, (55117/500000)⟩, ⟨15, true, (55117/500000)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 20, 21, 22, 23, 25, 26, 27, 28, 32, 34, 35, 37, 40, 41, 42, 43, 44, 46, 48, 54, 57, 58, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 71, 22, 90, 18, 89], ⟨26, true, (5131/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 10, 72, 23, 48, 29, 45], ⟨689, false, (287827/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 35, 73, 42, 45, 13], ⟨456, false, (404273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 67, 37, 44, 93, 39, 92], ⟨27, true, (212523/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 11, 73, 75, 77, 33, 32], ⟨468, true, (119961/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 63, 73, 7, 20, 80], ⟨279, true, (137971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 11, 30, 71, 37, 32, 22], ⟨78, true, (8067/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 12, 31, 72, 2, 26, 39], ⟨678, true, (153889/1000000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (153889/1000000)⟩, ⟨78, true, (8067/40000)⟩, ⟨279, true, (137971/1000000)⟩, ⟨468, true, (119961/1000000)⟩, ⟨27, true, (212523/1000000)⟩, ⟨456, false, (404273/1000000)⟩, ⟨689, false, (287827/500000)⟩, ⟨26, true, (5131/40000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 28, 29, 72, 43, 12, 92], ⟨67, true, (145537/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 67, 68, 1, 13, 35, 94], ⟨17, true, (102249/1000000)⟩⟩, ⟨.polynomial 42, [6, 96, 87], ⟨25, true, (398523/1000000)⟩⟩, ⟨.polynomial 46, [36, 97, 11], ⟨45, true, (42603/125000)⟩⟩, ⟨.polynomial 47, [98, 3, 74], ⟨56, true, (331537/1000000)⟩⟩, ⟨.polynomial 50, [93, 91, 14], ⟨245, true, (24789/62500)⟩⟩, ⟨.polynomial 51, [94, 90, 22], ⟨247, true, (341011/1000000)⟩⟩, ⟨.polynomial 93, [37, 86, 24], ⟨134, true, (431729/1000000)⟩⟩]
def state67 : List Endpoint := [⟨134, true, (431729/1000000)⟩, ⟨247, true, (341011/1000000)⟩, ⟨245, true, (24789/62500)⟩, ⟨56, true, (331537/1000000)⟩, ⟨45, true, (42603/125000)⟩, ⟨25, true, (398523/1000000)⟩, ⟨17, true, (102249/1000000)⟩, ⟨67, true, (145537/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [87, 86, 22], ⟨137, true, (338973/1000000)⟩⟩, ⟨.polynomial 55, [88, 20, 36], ⟨138, true, (83897/250000)⟩⟩, ⟨.polynomial 56, [89, 87, 25], ⟨139, true, (392063/1000000)⟩⟩, ⟨.polynomial 57, [21, 87, 77], ⟨389, true, (397111/1000000)⟩⟩, ⟨.polynomial 58, [20, 85, 84], ⟨145, true, (389/1250)⟩⟩, ⟨.polynomial 59, [86, 45, 26], ⟨149, true, (316933/1000000)⟩⟩, ⟨.polynomial 86, [30, 46, 81], ⟨469, true, (346547/1000000)⟩⟩, ⟨.polynomial 60, [87, 85, 29], ⟨156, true, (338973/1000000)⟩⟩]
def state68 : List Endpoint := [⟨156, true, (338973/1000000)⟩, ⟨469, true, (346547/1000000)⟩, ⟨149, true, (316933/1000000)⟩, ⟨145, true, (389/1250)⟩, ⟨389, true, (397111/1000000)⟩, ⟨139, true, (392063/1000000)⟩, ⟨138, true, (83897/250000)⟩, ⟨137, true, (338973/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 87, [44, 29, 82], ⟨189, true, (199097/500000)⟩⟩, ⟨.polynomial 61, [17, 84, 83], ⟨689, true, (339889/1000000)⟩⟩, ⟨.polynomial 62, [108, 105, 41, 56, 75], ⟨234, true, (134473/1000000)⟩⟩, ⟨.polynomial 63, [54, 9, 100, 99, 39], ⟨358, true, (160059/1000000)⟩⟩, ⟨.polynomial 64, [45, 95, 16, 101, 71], ⟨48, true, (53189/250000)⟩⟩, ⟨.polynomial 65, [2, 96, 15, 102, 72], ⟨248, true, (161411/1000000)⟩⟩, ⟨.polynomial 7, [14, 97, 103, 9, 73], ⟨148, true, (3528/15625)⟩⟩, ⟨.polynomial 66, [104, 97, 44, 98, 74], ⟨489, true, (9819/62500)⟩⟩]
def state69 : List Endpoint := [⟨489, true, (9819/62500)⟩, ⟨148, true, (3528/15625)⟩, ⟨248, true, (161411/1000000)⟩, ⟨48, true, (53189/250000)⟩, ⟨358, true, (160059/1000000)⟩, ⟨234, true, (134473/1000000)⟩, ⟨689, true, (339889/1000000)⟩, ⟨189, true, (199097/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨489, true, (9819/62500)⟩, ⟨148, true, (3528/15625)⟩, ⟨248, true, (161411/1000000)⟩, ⟨48, true, (53189/250000)⟩, ⟨358, true, (160059/1000000)⟩, ⟨689, true, (339889/1000000)⟩, ⟨189, true, (199097/500000)⟩, ⟨156, true, (338973/1000000)⟩, ⟨469, true, (346547/1000000)⟩, ⟨149, true, (316933/1000000)⟩, ⟨145, true, (389/1250)⟩, ⟨389, true, (397111/1000000)⟩, ⟨139, true, (392063/1000000)⟩, ⟨137, true, (338973/1000000)⟩, ⟨247, true, (341011/1000000)⟩, ⟨245, true, (24789/62500)⟩, ⟨56, true, (331537/1000000)⟩, ⟨25, true, (398523/1000000)⟩, ⟨17, true, (102249/1000000)⟩, ⟨678, true, (153889/1000000)⟩, ⟨78, true, (8067/40000)⟩, ⟨279, true, (137971/1000000)⟩, ⟨27, true, (212523/1000000)⟩, ⟨456, false, (404273/1000000)⟩, ⟨26, true, (5131/40000)⟩, ⟨457, true, (313/2500)⟩, ⟨368, true, (31311/250000)⟩, ⟨179, true, (125397/1000000)⟩, ⟨467, true, (155011/1000000)⟩, ⟨146, true, (205677/1000000)⟩, ⟨135, false, (215931/250000)⟩, ⟨128, true, (21721/62500)⟩, ⟨69, true, (99149/500000)⟩, ⟨13, true, (55117/500000)⟩, ⟨15, true, (55117/500000)⟩, ⟨359, true, (80851/250000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨129, false, (765659703/1562500000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨35, false, (874877/1000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212565130043/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 31, 32, 35, 37, 40, 41, 42, 46, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 68, [68, 63, 4, 10, 41], ⟨345, true, (136407/1000000)⟩⟩, ⟨.polynomial 69, [5, 63, 36, 64, 40], ⟨589, true, (73467/500000)⟩⟩, ⟨.polynomial 9, [87, 11, 83, 79, 48], ⟨14, true, (70417/500000)⟩⟩, ⟨.polynomial 10, [88, 9, 84, 34, 49], ⟨18, true, (14153/100000)⟩⟩, ⟨.polynomial 88, [80, 61, 78, 12, 27], ⟨269, true, (71951/500000)⟩⟩, ⟨.polynomial 95, [27, 66, 23, 19, 52], ⟨47, true, (30729/250000)⟩⟩, ⟨.polynomial 70, [81, 60, 27, 6, 51], ⟨479, true, (24637/250000)⟩⟩, ⟨.polynomial 89, [9, 39, 7, 31, 82, 87, 52], ⟨46, true, (8337/62500)⟩⟩]
def state70 : List Endpoint := [⟨46, true, (8337/62500)⟩, ⟨479, true, (24637/250000)⟩, ⟨47, true, (30729/250000)⟩, ⟨269, true, (71951/500000)⟩, ⟨18, true, (14153/100000)⟩, ⟨14, true, (70417/500000)⟩, ⟨589, true, (73467/500000)⟩, ⟨345, true, (136407/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [13, 23, 6, 84, 65, 10, 56], ⟨568, true, (221181/1000000)⟩⟩, ⟨.polynomial 74, [72, 88, 13, 85, 78, 83, 48], ⟨268, true, (52587/500000)⟩⟩, ⟨.polynomial 76, [12, 75, 10, 89, 85, 36, 55], ⟨346, true, (16651/125000)⟩⟩, ⟨.polynomial 77, [13, 67, 11, 84, 82, 36, 59], ⟨578, true, (133173/1000000)⟩⟩, ⟨.polynomial 78, [75, 25, 16, 73, 81, 72, 51], ⟨178, true, (179931/1000000)⟩⟩, ⟨.polynomial 79, [81, 93, 47, 39, 46, 4, 64], ⟨168, true, (58711/500000)⟩⟩, ⟨.polynomial 90, [98, 41, 48, 78, 47, 70, 44], ⟨79, true, (62247/500000)⟩⟩, ⟨.polynomial 80, [39, 7, 91], ⟨24, true, (354667/1000000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (354667/1000000)⟩, ⟨79, true, (62247/500000)⟩, ⟨168, true, (58711/500000)⟩, ⟨178, true, (179931/1000000)⟩, ⟨578, true, (133173/1000000)⟩, ⟨346, true, (16651/125000)⟩, ⟨268, true, (52587/500000)⟩, ⟨568, true, (221181/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [99, 8, 5], ⟨34, true, (899/2500)⟩⟩, ⟨.polynomial 91, [37, 2, 71], ⟨89, true, (419169/1000000)⟩⟩, ⟨.polynomial 29, [97, 13, 83], ⟨239, true, (164951/500000)⟩⟩, ⟨.polynomial 33, [91, 9, 38], ⟨278, true, (352063/1000000)⟩⟩, ⟨.polynomial 94, [9, 87, 49], ⟨134, true, (86377/200000)⟩⟩, ⟨.polynomial 83, [91, 85, 14], ⟨349, true, (84787/200000)⟩⟩, ⟨.polynomial 92, [50, 15, 77], ⟨469, true, (346559/1000000)⟩⟩, ⟨.polynomial 84, [10, 50, 77], ⟨189, true, (49791/125000)⟩⟩]
def state72 : List Endpoint := [⟨189, true, (49791/125000)⟩, ⟨469, true, (346559/1000000)⟩, ⟨349, true, (84787/200000)⟩, ⟨134, true, (86377/200000)⟩, ⟨278, true, (352063/1000000)⟩, ⟨239, true, (164951/500000)⟩, ⟨89, true, (419169/1000000)⟩, ⟨34, true, (899/2500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 39, [34], ⟨134, false, (861/1250)⟩⟩, ⟨.polynomial 39, [4], ⟨145, false, (113623/200000)⟩⟩, ⟨.polynomial 40, [25], ⟨135, false, (863593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 100, 109, 49, 30, 29, 90], ⟨478, true, (118361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 18, 108, 52, 25, 105, 29], ⟨146, true, (205743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 19, 109, 53, 23, 43, 1], ⟨467, true, (15519/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 66, 46, 113, 111, 42, 89], ⟨169, true, (20633/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 57, 111, 114, 49, 44, 18], ⟨167, true, (76529/500000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (76529/500000)⟩, ⟨169, true, (20633/100000)⟩, ⟨467, true, (15519/100000)⟩, ⟨146, true, (205743/1000000)⟩, ⟨478, true, (118361/1000000)⟩, ⟨135, false, (863593/1000000)⟩, ⟨145, false, (113623/200000)⟩, ⟨134, false, (861/1250)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨167, true, (76529/500000)⟩, ⟨169, true, (20633/100000)⟩, ⟨467, true, (15519/100000)⟩, ⟨146, true, (205743/1000000)⟩, ⟨135, false, (863593/1000000)⟩, ⟨145, false, (113623/200000)⟩, ⟨134, false, (861/1250)⟩, ⟨189, true, (49791/125000)⟩, ⟨469, true, (346559/1000000)⟩, ⟨349, true, (84787/200000)⟩, ⟨278, true, (352063/1000000)⟩, ⟨239, true, (164951/500000)⟩, ⟨89, true, (419169/1000000)⟩, ⟨34, true, (899/2500)⟩, ⟨24, true, (354667/1000000)⟩, ⟨168, true, (58711/500000)⟩, ⟨578, true, (133173/1000000)⟩, ⟨346, true, (16651/125000)⟩, ⟨268, true, (52587/500000)⟩, ⟨479, true, (24637/250000)⟩, ⟨47, true, (30729/250000)⟩, ⟨269, true, (71951/500000)⟩, ⟨18, true, (14153/100000)⟩, ⟨14, true, (70417/500000)⟩, ⟨345, true, (136407/1000000)⟩, ⟨489, true, (9819/62500)⟩, ⟨148, true, (3528/15625)⟩, ⟨248, true, (161411/1000000)⟩, ⟨48, true, (53189/250000)⟩, ⟨689, true, (339889/1000000)⟩, ⟨156, true, (338973/1000000)⟩, ⟨389, true, (397111/1000000)⟩, ⟨137, true, (338973/1000000)⟩, ⟨247, true, (341011/1000000)⟩, ⟨245, true, (24789/62500)⟩, ⟨25, true, (398523/1000000)⟩, ⟨17, true, (102249/1000000)⟩, ⟨78, true, (8067/40000)⟩, ⟨279, true, (137971/1000000)⟩, ⟨356, true, (34863/250000)⟩, ⟨357, true, (34351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨149, false, (287434869957/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (4240614641/6250000000)⟩, ⟨289, false, (874877/1000000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 39, 43, 45, 46, 47, 49, 50, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [51, 16, 37, 82, 81, 60, 7], ⟨179, true, (25083/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [42, 3, 74, 78, 85, 24, 37], ⟨16, true, (25473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 10, 23, 79, 80, 72, 33], ⟨368, true, (125327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 22, 41, 36, 81, 73, 34], ⟨378, true, (13221/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 33, 25, 22, 38, 68, 67], ⟨456, true, (210957/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 60, 43, 15, 39, 69, 68], ⟨457, true, (5011/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 74, 23, 91, 20, 90], ⟨26, true, (128329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 10, 75, 24, 53, 32, 50], ⟨689, false, (575627/1000000)⟩⟩]
def state74 : List Endpoint := [⟨689, false, (575627/1000000)⟩, ⟨26, true, (128329/1000000)⟩, ⟨457, true, (5011/40000)⟩, ⟨456, true, (210957/1000000)⟩, ⟨378, true, (13221/62500)⟩, ⟨368, true, (125327/1000000)⟩, ⟨16, true, (25473/250000)⟩, ⟨179, true, (25083/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 38, 76, 47, 50, 13], ⟨456, false, (404051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 70, 41, 49, 94, 44, 93], ⟨27, true, (106461/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 11, 76, 78, 80, 36, 35], ⟨468, true, (29997/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [57, 66, 76, 7, 22, 83], ⟨279, true, (34501/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 11, 31, 74, 40, 34, 24], ⟨78, true, (3156/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 12, 32, 75, 2, 28, 42], ⟨678, true, (153971/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [6, 69, 70, 0, 12, 36, 95], ⟨17, true, (102277/1000000)⟩⟩, ⟨.polynomial 46, [35, 97, 9], ⟨45, true, (341191/1000000)⟩⟩]
def state75 : List Endpoint := [⟨45, true, (341191/1000000)⟩, ⟨17, true, (102277/1000000)⟩, ⟨678, true, (153971/1000000)⟩, ⟨78, true, (3156/15625)⟩, ⟨279, true, (34501/250000)⟩, ⟨468, true, (29997/250000)⟩, ⟨27, true, (106461/500000)⟩, ⟨456, false, (404051/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨45, true, (341191/1000000)⟩, ⟨17, true, (102277/1000000)⟩, ⟨78, true, (3156/15625)⟩, ⟨279, true, (34501/250000)⟩, ⟨27, true, (106461/500000)⟩, ⟨456, false, (404051/1000000)⟩, ⟨26, true, (128329/1000000)⟩, ⟨457, true, (5011/40000)⟩, ⟨456, true, (210957/1000000)⟩, ⟨378, true, (13221/62500)⟩, ⟨368, true, (125327/1000000)⟩, ⟨179, true, (25083/200000)⟩, ⟨167, true, (76529/500000)⟩, ⟨467, true, (15519/100000)⟩, ⟨146, true, (205743/1000000)⟩, ⟨134, false, (861/1250)⟩, ⟨349, true, (84787/200000)⟩, ⟨239, true, (164951/500000)⟩, ⟨34, true, (899/2500)⟩, ⟨168, true, (58711/500000)⟩, ⟨479, true, (24637/250000)⟩, ⟨345, true, (136407/1000000)⟩, ⟨248, true, (161411/1000000)⟩, ⟨356, true, (34863/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (838313338593/1000000000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (874877/1000000)⟩, ⟨127, false, (5555863983/12500000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨58, false, (875989/1000000)⟩, ⟨38, false, (3165160594747/5500000000000)⟩, ⟨28, false, (197734201279/343750000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (116193664211/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 22, 25, 27, 29, 31, 35, 40, 43, 55, 58, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [56, 54, 8], ⟨245, true, (396957/1000000)⟩⟩, ⟨.polynomial 51, [57, 53, 14], ⟨247, true, (34119/100000)⟩⟩, ⟨.polynomial 54, [49, 48, 14], ⟨137, true, (169529/500000)⟩⟩, ⟨.polynomial 55, [50, 13, 22], ⟨138, true, (335749/1000000)⟩⟩, ⟨.polynomial 57, [13, 48, 38], ⟨389, true, (12423/31250)⟩⟩, ⟨.polynomial 58, [12, 46, 45], ⟨145, true, (12451/40000)⟩⟩, ⟨.polynomial 86, [19, 26, 41], ⟨469, true, (173369/500000)⟩⟩, ⟨.polynomial 60, [47, 45, 19], ⟨156, true, (169529/500000)⟩⟩]
def state76 : List Endpoint := [⟨156, true, (169529/500000)⟩, ⟨469, true, (173369/500000)⟩, ⟨145, true, (12451/40000)⟩, ⟨389, true, (12423/31250)⟩, ⟨138, true, (335749/1000000)⟩, ⟨137, true, (169529/500000)⟩, ⟨247, true, (34119/100000)⟩, ⟨245, true, (396957/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 62, [65, 63, 25, 30, 35], ⟨234, true, (67319/500000)⟩⟩, ⟨.polynomial 63, [30, 5, 58, 57, 24], ⟨358, true, (2503/15625)⟩⟩, ⟨.polynomial 64, [28, 53, 10, 59, 34], ⟨48, true, (42597/200000)⟩⟩, ⟨.polynomial 65, [2, 54, 10, 60, 35], ⟨248, true, (161563/1000000)⟩⟩, ⟨.polynomial 66, [61, 54, 28, 55, 36], ⟨489, true, (157107/1000000)⟩⟩, ⟨.polynomial 68, [61, 56, 3, 7, 38], ⟨345, true, (136471/1000000)⟩⟩, ⟨.polynomial 88, [70, 51, 68, 7, 19], ⟨269, true, (5761/40000)⟩⟩, ⟨.polynomial 95, [19, 56, 16, 13, 43], ⟨47, true, (61531/500000)⟩⟩]
def state77 : List Endpoint := [⟨47, true, (61531/500000)⟩, ⟨269, true, (5761/40000)⟩, ⟨345, true, (136471/1000000)⟩, ⟨489, true, (157107/1000000)⟩, ⟨248, true, (161563/1000000)⟩, ⟨48, true, (42597/200000)⟩, ⟨358, true, (2503/15625)⟩, ⟨234, true, (67319/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 70, [71, 50, 19, 3, 43], ⟨479, true, (49277/500000)⟩⟩, ⟨.polynomial 74, [60, 75, 7, 73, 66, 71, 41], ⟨268, true, (21043/200000)⟩⟩, ⟨.polynomial 76, [6, 63, 5, 76, 73, 28, 45], ⟨346, true, (133291/1000000)⟩⟩, ⟨.polynomial 77, [7, 55, 6, 72, 70, 26, 48], ⟨578, true, (133249/1000000)⟩⟩, ⟨.polynomial 78, [63, 17, 10, 61, 69, 60, 44], ⟨178, true, (179997/1000000)⟩⟩, ⟨.polynomial 29, [79, 6, 66], ⟨239, true, (13201/40000)⟩⟩, ⟨.polynomial 94, [3, 69, 36], ⟨134, true, (216017/500000)⟩⟩, ⟨.polynomial 83, [73, 67, 6], ⟨349, true, (423941/1000000)⟩⟩]
def state78 : List Endpoint := [⟨349, true, (423941/1000000)⟩, ⟨134, true, (216017/500000)⟩, ⟨239, true, (13201/40000)⟩, ⟨178, true, (179997/1000000)⟩, ⟨578, true, (133249/1000000)⟩, ⟨346, true, (133291/1000000)⟩, ⟨268, true, (21043/200000)⟩, ⟨479, true, (49277/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 84, [3, 35, 58], ⟨189, true, (99603/250000)⟩⟩, ⟨.polynomial 39, [2], ⟨145, false, (283983/500000)⟩⟩, ⟨.polynomial 40, [12], ⟨135, false, (863529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 80, 88, 31, 16, 15, 70], ⟨478, true, (29603/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 10, 87, 34, 12, 26, 0], ⟨467, true, (1941/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 39, 88, 91, 30, 26, 8], ⟨167, true, (153101/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 10, 32, 91, 90, 69, 5], ⟨179, true, (7839/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 14, 34, 29, 88, 80, 26], ⟨378, true, (52941/250000)⟩⟩]
def state79 : List Endpoint := [⟨378, true, (52941/250000)⟩, ⟨179, true, (7839/62500)⟩, ⟨167, true, (153101/1000000)⟩, ⟨467, true, (1941/12500)⟩, ⟨478, true, (29603/250000)⟩, ⟨135, false, (863529/1000000)⟩, ⟨145, false, (283983/500000)⟩, ⟨189, true, (99603/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨378, true, (52941/250000)⟩, ⟨179, true, (7839/62500)⟩, ⟨167, true, (153101/1000000)⟩, ⟨467, true, (1941/12500)⟩, ⟨135, false, (863529/1000000)⟩, ⟨145, false, (283983/500000)⟩, ⟨349, true, (423941/1000000)⟩, ⟨239, true, (13201/40000)⟩, ⟨479, true, (49277/500000)⟩, ⟨156, true, (169529/500000)⟩, ⟨356, true, (34863/250000)⟩, ⟨345, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (874877/1000000)⟩, ⟨249, false, (874877/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 5, 6, 8, 10, 15, 24, 55, 56, 58, 59, 61, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 95, 96] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [4, 9, 25, 10, 11, 5], ⟨456, false, (403939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [13, 16, 23, 1, 8, 28], ⟨279, true, (6901/50000)⟩⟩, ⟨.polynomial 51, [33, 30, 5], ⟨247, true, (2133/6250)⟩⟩, ⟨.polynomial 54, [28, 27, 5], ⟨137, true, (339101/1000000)⟩⟩, ⟨.polynomial 57, [4, 26, 19], ⟨389, true, (99441/250000)⟩⟩, ⟨.polynomial 86, [8, 13, 21], ⟨469, true, (173417/500000)⟩⟩, ⟨.polynomial 66, [32, 26, 12, 27, 17], ⟨489, true, (157109/1000000)⟩⟩, ⟨.polynomial 88, [38, 24, 36, 1, 6], ⟨269, true, (144087/1000000)⟩⟩]
def state80 : List Endpoint := [⟨269, true, (144087/1000000)⟩, ⟨489, true, (157109/1000000)⟩, ⟨469, true, (173417/500000)⟩, ⟨389, true, (99441/250000)⟩, ⟨137, true, (339101/1000000)⟩, ⟨247, true, (2133/6250)⟩, ⟨279, true, (6901/50000)⟩, ⟨456, false, (403939/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 70, [38, 23, 6, 1, 21], ⟨479, true, (49279/500000)⟩⟩, ⟨.polynomial 29, [42, 1, 32], ⟨239, true, (330087/1000000)⟩⟩, ⟨.polynomial 97, [29, 1, 11], ⟨149, true, (158491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [25, 2, 9, 8, 43, 37, 6], ⟨378, true, (42377/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [24, 27, 34, 0, 2, 39], ⟨279, true, (138029/1000000)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (138029/1000000)⟩, ⟨378, true, (42377/200000)⟩, ⟨149, true, (158491/500000)⟩, ⟨239, true, (330087/1000000)⟩, ⟨479, true, (49279/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-330087/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-158491/500000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-339101/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-144087/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-138029/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (330087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((330087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (158491/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((158491/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨137, true, (339101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((339101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (144087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((144087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (138029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((138029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((15529/125000),(574467/1000000)), ((125803/1000000),(136053/250000)), ((455787/1000000),(874197/1000000)), ((425533/1000000),(863479/1000000)), ((450547/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((15529/125000),(31657/55000)), ((125803/1000000),(411921/1000000)), ((793777/1000000),1)]

def box0 : Box := [((3101/25000),(287399/500000)), ((125123/1000000),(54479/100000)), ((45521/100000),(874877/1000000)), ((212601/500000),(867279/1000000)), ((224743/500000),(874877/1000000)), ((2657/6250),(864367/1000000)), ((16691/62500),(142137/200000)), ((124011/1000000),(482379/1000000)), ((4106/15625),(198269/400000)), ((568631/1000000),(85243/100000)), ((819123/1000000),1), ((3101/25000),(31657/55000)), ((125123/1000000),(20647/50000)), ((396627/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(3101/25000)⟩, ⟨1,11,true,(3101/25000)⟩, ⟨2,1,false,(54479/100000)⟩, ⟨2,2,true,(45521/100000)⟩, ⟨3,10,true,(819123/1000000)⟩, ⟨3,13,true,(396627/500000)⟩, ⟨4,4,true,(224743/500000)⟩, ⟨5,5,false,(864367/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3101/25000),(287399/500000)), ((125123/1000000),(54479/100000)), ((45521/100000),(874877/1000000)), ((212601/500000),(867279/1000000)), ((224743/500000),(874877/1000000)), ((2657/6250),(864367/1000000)), ((26921/100000),(177637/250000)), ((3101/25000),(96471/200000)), ((16447/62500),(198269/400000)), ((571861/1000000),(852169/1000000)), ((819123/1000000),1), ((3101/25000),(31657/55000)), ((125123/1000000),(103189/250000)), ((396627/500000),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(3101/25000)⟩, ⟨7,9,true,(571861/1000000)⟩, ⟨8,9,false,(852169/1000000)⟩, ⟨9,6,false,(177637/250000)⟩, ⟨10,6,true,(26921/100000)⟩, ⟨11,8,true,(16447/62500)⟩, ⟨12,7,false,(96471/200000)⟩, ⟨13,12,false,(103189/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3101/25000),(143639/250000)), ((6281/50000),(54479/100000)), ((45521/100000),(43719/50000)), ((106361/250000),(864367/1000000)), ((224743/500000),(43719/50000)), ((212601/500000),(864367/1000000)), ((26921/100000),(177637/250000)), ((3101/25000),(96471/200000)), ((16447/62500),(198269/400000)), ((571861/1000000),(852169/1000000)), ((819123/1000000),1), ((3101/25000),(31657/55000)), ((6281/50000),(103189/250000)), ((396627/500000),1)]
def cutGroup2 : List Cut := [⟨14,3,false,(864367/1000000)⟩, ⟨14,5,true,(212601/500000)⟩, ⟨15,2,false,(43719/50000)⟩, ⟨16,4,false,(43719/50000)⟩, ⟨17,12,true,(6281/50000)⟩, ⟨18,1,true,(6281/50000)⟩, ⟨19,3,true,(106361/250000)⟩, ⟨20,0,false,(143639/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24841/200000),(143639/250000)), ((7853/62500),(544293/1000000)), ((91147/200000),(43719/50000)), ((106361/250000),(864367/1000000)), ((224743/500000),(43719/50000)), ((212601/500000),(864367/1000000)), ((26921/100000),(177637/250000)), ((3101/25000),(96471/200000)), ((16447/62500),(198269/400000)), ((571861/1000000),(852169/1000000)), ((12807/15625),1), ((124209/1000000),(31657/55000)), ((7853/62500),(103189/250000)), ((79373/100000),1)]
def cutGroup3 : List Cut := [⟨0,0,true,(24841/200000)⟩, ⟨21,1,true,(7853/62500)⟩, ⟨22,12,true,(7853/62500)⟩, ⟨1,11,true,(124209/1000000)⟩, ⟨2,1,false,(544293/1000000)⟩, ⟨2,2,true,(91147/200000)⟩, ⟨3,10,true,(12807/15625)⟩, ⟨3,13,true,(79373/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24841/200000),(143639/250000)), ((7853/62500),(544293/1000000)), ((91147/200000),(54647/62500)), ((106361/250000),(864367/1000000)), ((450437/1000000),(43719/50000)), ((212601/500000),(864059/1000000)), ((53947/200000),(354923/500000)), ((62107/500000),(96471/200000)), ((16447/62500),(198269/400000)), ((114397/200000),(851259/1000000)), ((12807/15625),1), ((124209/1000000),(31657/55000)), ((7853/62500),(103189/250000)), ((79373/100000),1)]
def cutGroup4 : List Cut := [⟨23,2,false,(54647/62500)⟩, ⟨4,4,true,(450437/1000000)⟩, ⟨5,5,false,(864059/1000000)⟩, ⟨6,7,true,(62107/500000)⟩, ⟨7,9,true,(114397/200000)⟩, ⟨8,9,false,(851259/1000000)⟩, ⟨9,6,false,(354923/500000)⟩, ⟨10,6,true,(53947/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24841/200000),(143639/250000)), ((7853/62500),(544293/1000000)), ((91147/200000),(874299/1000000)), ((106361/250000),(864059/1000000)), ((450437/1000000),(874299/1000000)), ((106361/250000),(864059/1000000)), ((53947/200000),(354923/500000)), ((62107/500000),(96457/200000)), ((263677/1000000),(198269/400000)), ((114397/200000),(851259/1000000)), ((12807/15625),1), ((124209/1000000),(31657/55000)), ((7853/62500),(82403/200000)), ((79373/100000),1)]
def cutGroup5 : List Cut := [⟨11,8,true,(263677/1000000)⟩, ⟨12,7,false,(96457/200000)⟩, ⟨13,12,false,(82403/200000)⟩, ⟨14,3,false,(864059/1000000)⟩, ⟨14,5,true,(106361/250000)⟩, ⟨24,4,false,(54647/62500)⟩, ⟨15,2,false,(874299/1000000)⟩, ⟨16,4,false,(874299/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15529/125000),(574517/1000000)), ((1257/10000),(136053/250000)), ((455787/1000000),(874299/1000000)), ((425483/1000000),(864059/1000000)), ((450437/1000000),(874299/1000000)), ((106361/250000),(864059/1000000)), ((53947/200000),(354923/500000)), ((62107/500000),(96457/200000)), ((263677/1000000),(198269/400000)), ((114397/200000),(851259/1000000)), ((12807/15625),1), ((15529/125000),(31657/55000)), ((1257/10000),(82403/200000)), ((79373/100000),1)]
def cutGroup6 : List Cut := [⟨17,12,true,(1257/10000)⟩, ⟨18,1,true,(1257/10000)⟩, ⟨19,3,true,(425483/1000000)⟩, ⟨20,0,false,(574517/1000000)⟩, ⟨0,0,true,(15529/125000)⟩, ⟨1,11,true,(15529/125000)⟩, ⟨2,1,false,(136053/250000)⟩, ⟨2,2,true,(455787/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15529/125000),(574517/1000000)), ((1257/10000),(136053/250000)), ((455787/1000000),(874299/1000000)), ((425483/1000000),(864059/1000000)), ((450547/1000000),(874299/1000000)), ((106361/250000),(863479/1000000)), ((53947/200000),(88721/125000)), ((15529/125000),(96457/200000)), ((263677/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((15529/125000),(31657/55000)), ((1257/10000),(82403/200000)), ((793777/1000000),1)]
def cutGroup7 : List Cut := [⟨3,10,true,(8197/10000)⟩, ⟨3,13,true,(793777/1000000)⟩, ⟨4,4,true,(450547/1000000)⟩, ⟨5,5,false,(863479/1000000)⟩, ⟨6,7,true,(15529/125000)⟩, ⟨7,9,true,(286049/500000)⟩, ⟨8,9,false,(851131/1000000)⟩, ⟨9,6,false,(88721/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15529/125000),(574517/1000000)), ((1257/10000),(136053/250000)), ((455787/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((450547/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((15529/125000),(31657/55000)), ((1257/10000),(411921/1000000)), ((793777/1000000),1)]
def cutGroup8 : List Cut := [⟨10,6,true,(269787/1000000)⟩, ⟨11,8,true,(263729/1000000)⟩, ⟨12,7,false,(482273/1000000)⟩, ⟨13,12,false,(411921/1000000)⟩, ⟨14,3,false,(863479/1000000)⟩, ⟨14,5,true,(425483/1000000)⟩, ⟨15,2,false,(874197/1000000)⟩, ⟨16,4,false,(874197/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,12,true,(125803/1000000)⟩, ⟨18,1,true,(125803/1000000)⟩, ⟨19,3,true,(425533/1000000)⟩, ⟨20,0,false,(574467/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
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
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmpl
