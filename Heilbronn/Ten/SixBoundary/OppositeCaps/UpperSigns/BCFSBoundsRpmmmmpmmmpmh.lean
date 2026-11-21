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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmmmpmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmpmh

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

def splitBox : Box := [((31/251),(555421/1000000)), ((31/251),(251557/500000)), ((248443/500000),(220/251)), ((23343/55000),(220/251)), ((233003/500000),(220/251)), ((444579/1000000),(220/251)), ((145329/500000),(35161/50000)), ((43301/200000),(56949/100000)), ((498021/1000000),(365241/500000)), ((522851/1000000),(220/251)), ((1419/2000),1), ((31/251),(6439/12500)), ((31/251),(505687/1000000)), ((372393/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62264041782091/251000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5641013395471/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((12499255679/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8956403902497/125500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((232269191/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1939971916093/25100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58000261217909/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4606338837/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((201275774223/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨578, false, (24611976749/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26157365017/31500500000)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (7651668396969/12550000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52721730801/63001000000)⟩, ⟨28, false, (6908067/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (58000261217909/251000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (872800629/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (21782910067/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21782910067/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (24611976749/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((24611976749/63001000000))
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
    cap_seed hs (5,1,8) true (52721730801/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52721730801/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (87680761/126002000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((87680761/126002000))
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
    cap_seed hs (4,1,9) false (6221776700303/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((6221776700303/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143846051/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143846051/251000000))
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
    cap_seed hs (3,4,9) true (26157365017/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26157365017/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (1216205865889/2761000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((1216205865889/2761000000000))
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
    cap_seed hs (2,1,8) false (655101859/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((655101859/787512500))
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
    cap_seed hs (2,5,8) false (26277503657/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26277503657/31500500000))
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
    cap_seed hs (0,5,6) false (7651668396969/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((7651668396969/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52334750547/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52334750547/63001000000))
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
    cap_seed hs (0,3,4) true (52721730801/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52721730801/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6908067/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6908067/12550000))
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
    floor_seed hs (3,4,1) true (107153949/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107153949/251000000))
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
    floor_seed hs (2,1,7) false (58000261217909/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58000261217909/251000000000000))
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
    floor_seed hs (2,4,1) true (2389396955667/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2389396955667/5500000000000))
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
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (872800629/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-872800629/7875125000))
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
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
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 3 5 1 8
def clause : Clause := [[(-1,[135, 489]), (1,[158, 349]), (-1,[138, 459]), (-1,[358, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 1 6 8
def clause : Clause := [[(1,[16, 578]), (-1,[168, 57]), (-1,[68, 157]), (-1,[18, 567])]]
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
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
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
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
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
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [97, 89, 70], ⟨25, true, (29683/100000)⟩⟩, ⟨.polynomial 1, [71, 68, 42], ⟨125, true, (104269/250000)⟩⟩, ⟨.polynomial 2, [102, 93, 101, 98, 33], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [103, 91, 2, 98, 31], ⟨28, true, (105131/1000000)⟩⟩, ⟨.polynomial 4, [100, 87, 99, 94, 28], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [93, 90, 92, 91, 27], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [85, 78, 84, 79, 21], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [83, 78, 82, 5, 27], ⟨126, true, (7173/62500)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (7173/62500)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (105131/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (104269/250000)⟩, ⟨25, true, (29683/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [108, 67, 104, 87, 29], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [72, 64, 70, 69, 23], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [3, 53, 82, 71, 22], ⟨248, true, (112413/1000000)⟩⟩, ⟨.polynomial 11, [73, 54, 72, 56, 23], ⟨148, true, (43671/250000)⟩⟩, ⟨.polynomial 12, [108, 82, 101, 94, 43], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [102, 82, 101, 83, 44], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [8, 50, 102, 54, 18], ⟨59, true, (22309/200000)⟩⟩, ⟨.polynomial 15, [12, 55, 100, 75, 24], ⟨15, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (21567/200000)⟩, ⟨59, true, (22309/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (43671/250000)⟩, ⟨248, true, (112413/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [102, 61, 101, 4, 16], ⟨14, true, (136357/1000000)⟩⟩, ⟨.polynomial 17, [91, 50, 81, 61, 23], ⟨279, true, (137291/1000000)⟩⟩, ⟨.polynomial 18, [58, 9, 72, 106, 76, 104, 29], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 19, [57, 10, 70, 107, 77, 102, 41], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 20, [77, 90, 73, 18, 76, 91, 41], ⟨167, true, (97457/1000000)⟩⟩, ⟨.polynomial 21, [78, 89, 72, 19, 75, 92, 42], ⟨169, true, (120429/1000000)⟩⟩, ⟨.polynomial 22, [55, 99, 65, 92, 66, 91, 39], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 23, [113, 77, 61, 20, 8, 80, 34], ⟨69, true, (134409/1000000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (134409/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (120429/1000000)⟩, ⟨167, true, (97457/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨279, true, (137291/1000000)⟩, ⟨14, true, (136357/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 75, 67, 105, 96, 76, 39], ⟨346, true, (115167/1000000)⟩⟩, ⟨.polynomial 25, [24, 71, 95, 8, 114, 101, 33], ⟨27, true, (28159/200000)⟩⟩, ⟨.polynomial 26, [10, 3, 112, 75, 114, 72, 30], ⟨47, true, (30363/250000)⟩⟩, ⟨.polynomial 27, [87, 70, 82, 74, 17, 72, 39], ⟨158, true, (2419/8000)⟩⟩, ⟨.polynomial 28, [63, 117, 111, 69, 114, 67, 30], ⟨16, true, (110697/1000000)⟩⟩, ⟨.polynomial 29, [123, 64, 77, 0, 121, 71, 53], ⟨146, true, (65079/500000)⟩⟩, ⟨.polynomial 30, [20, 114, 118, 83, 21, 69, 58], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 31, [3, 82, 86, 69, 21, 9, 42], ⟨689, true, (34103/250000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (34103/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (65079/500000)⟩, ⟨16, true, (110697/1000000)⟩, ⟨158, true, (2419/8000)⟩, ⟨47, true, (30363/250000)⟩, ⟨27, true, (28159/200000)⟩, ⟨346, true, (115167/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨689, true, (34103/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (65079/500000)⟩, ⟨16, true, (110697/1000000)⟩, ⟨47, true, (30363/250000)⟩, ⟨27, true, (28159/200000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨69, true, (134409/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (120429/1000000)⟩, ⟨167, true, (97457/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨279, true, (137291/1000000)⟩, ⟨14, true, (136357/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (7173/62500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (105131/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (7651668396969/12550000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52721730801/63001000000)⟩, ⟨28, false, (6908067/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 27, 28, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 89, 92, 93, 94, 95, 97, 98, 102, 103, 104, 106, 107, 111, 112, 113, 115, 117, 120, 121, 122, 124, 125, 128, 130, 131, 132] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 50, 67, 53, 17, 51, 24], ⟨379, true, (30171/250000)⟩⟩, ⟨.polynomial 33, [88, 51, 56, 13, 87, 1, 23], ⟨67, true, (24727/250000)⟩⟩, ⟨.polynomial 34, [7, 88, 77], ⟨25, true, (65359/200000)⟩⟩, ⟨.polynomial 35, [7, 89, 66], ⟨45, true, (76863/250000)⟩⟩, ⟨.polynomial 36, [90, 2, 59], ⟨56, true, (71227/250000)⟩⟩, ⟨.polynomial 37, [91, 46, 20], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 38, [9, 89, 58], ⟨18, true, (296697/1000000)⟩⟩, ⟨.polynomial 39, [5, 90, 8], ⟨78, true, (143921/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (143921/500000)⟩, ⟨18, true, (296697/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (71227/250000)⟩, ⟨45, true, (76863/250000)⟩, ⟨25, true, (65359/200000)⟩, ⟨67, true, (24727/250000)⟩, ⟨379, true, (30171/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 84, 19], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 41, [84, 22, 62], ⟨259, true, (323291/1000000)⟩⟩, ⟨.polynomial 42, [41, 26, 67], ⟨137, false, (10193/15625)⟩⟩, ⟨.polynomial 43, [27, 10, 64], ⟨359, true, (344827/1000000)⟩⟩, ⟨.polynomial 44, [80, 78, 22], ⟨137, true, (283457/1000000)⟩⟩, ⟨.polynomial 45, [81, 78, 22], ⟨139, true, (306429/1000000)⟩⟩, ⟨.polynomial 46, [22, 72, 64], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 47, [72, 70, 25], ⟨156, true, (283457/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (283457/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (306429/1000000)⟩, ⟨137, true, (283457/1000000)⟩, ⟨359, true, (344827/1000000)⟩, ⟨137, false, (10193/15625)⟩, ⟨259, true, (323291/1000000)⟩, ⟨235, true, (320179/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [31, 69, 66], ⟨589, true, (317143/1000000)⟩⟩, ⟨.polynomial 49, [71, 59], ⟨59, true, (112719/1000000)⟩⟩, ⟨.polynomial 50, [11, 12], ⟨17, true, (107497/1000000)⟩⟩, ⟨.polynomial 51, [86, 8], ⟨378, true, (20217/200000)⟩⟩, ⟨.polynomial 52, [84], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 53, [90], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 101, 111, 113, 70, 65], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [71, 98, 109, 28, 116, 68], ⟨37, false, (627687/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (20217/200000)⟩, ⟨17, true, (107497/1000000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨589, true, (317143/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [72, 99, 110, 29, 45, 65], ⟨78, false, (156513/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [73, 100, 111, 30, 74, 62], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [74, 101, 112, 31, 73, 61], ⟨278, false, (341757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 102, 113, 32, 117, 18], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [74, 34, 117, 48, 9, 15, 88], ⟨167, true, (116161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 40, 24, 49, 113, 15, 85], ⟨169, true, (1299/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 95, 37, 50, 118, 100, 15], ⟨468, true, (138229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [75, 96, 38, 51, 116, 48, 14], ⟨568, true, (101689/500000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (101689/500000)⟩, ⟨468, true, (138229/1000000)⟩, ⟨169, true, (1299/8000)⟩, ⟨167, true, (116161/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (156513/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 97, 39, 52, 24, 12, 82], ⟨678, true, (116121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 96, 119, 37, 117, 92, 89], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [11, 89, 32, 120, 122, 96, 3], ⟨478, true, (6451/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 90, 33, 121, 120, 3], ⟨578, true, (8737/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 88, 119, 39, 32, 100, 98], ⟨456, true, (142459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 4, 120, 35, 130, 118, 117], ⟨236, true, (12063/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 1, 114, 117, 115, 28], ⟨269, true, (137113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 41, 58, 118, 119, 109, 106], ⟨368, true, (22547/200000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨269, true, (137113/1000000)⟩, ⟨236, true, (12063/100000)⟩, ⟨456, true, (142459/1000000)⟩, ⟨578, true, (8737/62500)⟩, ⟨478, true, (6451/50000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨678, true, (116121/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨269, true, (137113/1000000)⟩, ⟨236, true, (12063/100000)⟩, ⟨578, true, (8737/62500)⟩, ⟨478, true, (6451/50000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (101689/500000)⟩, ⟨468, true, (138229/1000000)⟩, ⟨169, true, (1299/8000)⟩, ⟨167, true, (116161/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (156513/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨156, true, (283457/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (306429/1000000)⟩, ⟨137, true, (283457/1000000)⟩, ⟨359, true, (344827/1000000)⟩, ⟨18, true, (296697/1000000)⟩, ⟨56, true, (71227/250000)⟩, ⟨45, true, (76863/250000)⟩, ⟨25, true, (65359/200000)⟩, ⟨379, true, (30171/250000)⟩, ⟨689, true, (34103/250000)⟩, ⟨14, true, (136357/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (7173/62500)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 26, 27, 28, 33, 35, 36, 37, 39, 40, 54, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 88, 90, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 123, 124, 125, 126, 128, 129, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [45, 57, 75, 32, 79, 63, 4], ⟨467, true, (118763/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 29, 2, 76, 89, 24, 84], ⟨16, true, (24973/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 63, 23, 12, 91, 28, 90], ⟨27, true, (5269/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [44, 60, 3, 73, 30, 8, 59], ⟨679, true, (100827/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [44, 12, 72, 74, 75, 26], ⟨356, true, (28003/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 13, 73, 75, 47, 65], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 67, 69, 72, 93, 30, 4], ⟨67, true, (129313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 68, 70, 73, 93, 91, 30], ⟨78, true, (349217/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (349217/1000000)⟩, ⟨67, true, (129313/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨356, true, (28003/200000)⟩, ⟨679, true, (100827/1000000)⟩, ⟨27, true, (5269/31250)⟩, ⟨16, true, (24973/200000)⟩, ⟨467, true, (118763/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 69, 71, 74, 15, 14, 65], ⟨678, true, (118251/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [45, 65, 71, 13, 38, 32, 92], ⟨17, true, (126017/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 19, 69, 71, 40, 79, 10], ⟨378, true, (137409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [45, 7, 69, 70, 76, 18, 30], ⟨478, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 68, 70, 15, 83, 81, 32], ⟨137, true, (340357/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 69, 71, 16, 8, 13, 81], ⟨367, true, (101977/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [47, 70, 72, 17, 32, 71, 22], ⟨167, true, (66319/500000)⟩⟩, ⟨.polynomial 54, [1, 74], ⟨35, true, (701827/1000000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (701827/1000000)⟩, ⟨167, true, (66319/500000)⟩, ⟨367, true, (101977/1000000)⟩, ⟨137, true, (340357/1000000)⟩, ⟨478, true, (26217/200000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨17, true, (126017/1000000)⟩, ⟨678, true, (118251/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [75, 7], ⟨58, true, (718101/1000000)⟩⟩, ⟨.polynomial 56, [93, 13], ⟨249, true, (700677/1000000)⟩⟩, ⟨.polynomial 57, [4, 77], ⟨135, true, (701827/1000000)⟩⟩, ⟨.polynomial 0, [16, 104, 96], ⟨25, true, (22163/62500)⟩⟩, ⟨.polynomial 58, [107, 102, 27], ⟨48, true, (324229/1000000)⟩⟩, ⟨.polynomial 59, [106, 14, 80], ⟨56, true, (315313/1000000)⟩⟩, ⟨.polynomial 60, [73, 0, 104], ⟨568, false, (234091/500000)⟩⟩, ⟨.polynomial 61, [21, 105, 80], ⟨18, true, (62173/200000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (62173/200000)⟩, ⟨568, false, (234091/500000)⟩, ⟨56, true, (315313/1000000)⟩, ⟨48, true, (324229/1000000)⟩, ⟨25, true, (22163/62500)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (718101/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [26, 102, 19], ⟨235, true, (70729/200000)⟩⟩, ⟨.polynomial 63, [27, 101, 11], ⟨237, true, (315607/1000000)⟩⟩, ⟨.polynomial 64, [106, 102, 25], ⟨247, true, (304763/1000000)⟩⟩, ⟨.polynomial 65, [105, 102, 33], ⟨258, true, (194689/500000)⟩⟩, ⟨.polynomial 66, [38, 55, 86], ⟨359, true, (350377/1000000)⟩⟩, ⟨.polynomial 67, [99, 29, 86], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 68, [100, 98, 38], ⟨139, true, (2787/8000)⟩⟩, ⟨.polynomial 69, [94, 93, 36], ⟨149, true, (304069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨139, true, (2787/8000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350377/1000000)⟩, ⟨258, true, (194689/500000)⟩, ⟨247, true, (304763/1000000)⟩, ⟨237, true, (315607/1000000)⟩, ⟨235, true, (70729/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨139, true, (2787/8000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350377/1000000)⟩, ⟨258, true, (194689/500000)⟩, ⟨247, true, (304763/1000000)⟩, ⟨237, true, (315607/1000000)⟩, ⟨235, true, (70729/200000)⟩, ⟨18, true, (62173/200000)⟩, ⟨568, false, (234091/500000)⟩, ⟨56, true, (315313/1000000)⟩, ⟨48, true, (324229/1000000)⟩, ⟨25, true, (22163/62500)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (718101/1000000)⟩, ⟨35, true, (701827/1000000)⟩, ⟨167, true, (66319/500000)⟩, ⟨367, true, (101977/1000000)⟩, ⟨137, true, (340357/1000000)⟩, ⟨478, true, (26217/200000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨17, true, (126017/1000000)⟩, ⟨78, true, (349217/1000000)⟩, ⟨67, true, (129313/1000000)⟩, ⟨679, true, (100827/1000000)⟩, ⟨27, true, (5269/31250)⟩, ⟨236, true, (12063/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (156513/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨45, true, (76863/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 34, 37, 43, 44, 45, 46, 47, 48, 49, 57, 62, 63, 65, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 108, 109, 110, 112, 113, 114, 115, 117, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [20, 65, 59], ⟨489, true, (63417/200000)⟩⟩, ⟨.polynomial 71, [65, 63, 18], ⟨156, true, (159319/500000)⟩⟩, ⟨.polynomial 72, [64, 63, 27], ⟨569, true, (286827/1000000)⟩⟩, ⟨.polynomial 3, [89, 18, 15, 41, 60], ⟨28, true, (57759/500000)⟩⟩, ⟨.polynomial 4, [20, 85, 42, 14, 58], ⟨36, true, (54717/500000)⟩⟩, ⟨.polynomial 5, [20, 87, 40, 13, 57], ⟨15, true, (116171/1000000)⟩⟩, ⟨.polynomial 8, [92, 43, 22, 86, 57], ⟨38, true, (100631/1000000)⟩⟩, ⟨.polynomial 9, [82, 9, 80, 20, 41], ⟨358, true, (141699/1000000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨15, true, (116171/1000000)⟩, ⟨36, true, (54717/500000)⟩, ⟨28, true, (57759/500000)⟩, ⟨569, true, (286827/1000000)⟩, ⟨156, true, (159319/500000)⟩, ⟨489, true, (63417/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [24, 85, 91, 15, 66], ⟨357, true, (142259/1000000)⟩⟩, ⟨.polynomial 13, [92, 13, 24, 86, 67], ⟨578, true, (37317/250000)⟩⟩, ⟨.polynomial 73, [4, 1, 93, 23, 67], ⟨157, true, (46661/500000)⟩⟩, ⟨.polynomial 74, [24, 79, 3, 81, 51], ⟨345, true, (125237/1000000)⟩⟩, ⟨.polynomial 75, [22, 72, 93, 10, 21], ⟨16, true, (15741/125000)⟩⟩, ⟨.polynomial 76, [76, 8, 14, 23, 16, 0, 58], ⟨69, true, (46819/250000)⟩⟩, ⟨.polynomial 77, [76, 7, 32, 29, 5, 95, 45], ⟨356, true, (38263/250000)⟩⟩, ⟨.polynomial 78, [83, 42, 7, 94, 88, 93, 48], ⟨268, true, (13499/125000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (13499/125000)⟩, ⟨356, true, (38263/250000)⟩, ⟨69, true, (46819/250000)⟩, ⟨16, true, (15741/125000)⟩, ⟨345, true, (125237/1000000)⟩, ⟨157, true, (46661/500000)⟩, ⟨578, true, (37317/250000)⟩, ⟨357, true, (142259/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [26, 37, 97, 7, 31, 34, 48], ⟨568, true, (206769/1000000)⟩⟩, ⟨.polynomial 26, [11, 37, 25, 86, 32, 83, 57], ⟨47, true, (33137/250000)⟩⟩, ⟨.polynomial 80, [104, 16, 25, 5, 30, 90, 75], ⟨126, true, (122243/1000000)⟩⟩, ⟨.polynomial 29, [55, 79, 87, 6, 30, 17, 73], ⟨146, true, (40963/250000)⟩⟩, ⟨.polynomial 81, [14, 79, 28, 81, 35, 48, 60], ⟨79, true, (148773/1000000)⟩⟩, ⟨.polynomial 32, [34, 80, 23, 82, 13, 49, 61], ⟨379, true, (131187/1000000)⟩⟩, ⟨.polynomial 82, [17, 46, 40], ⟨37, true, (85181/250000)⟩⟩, ⟨.polynomial 35, [5, 106, 92], ⟨45, true, (79637/250000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (79637/250000)⟩, ⟨37, true, (85181/250000)⟩, ⟨379, true, (131187/1000000)⟩, ⟨79, true, (148773/1000000)⟩, ⟨146, true, (40963/250000)⟩, ⟨126, true, (122243/1000000)⟩, ⟨47, true, (33137/250000)⟩, ⟨568, true, (206769/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [78, 105, 7], ⟨56, false, (288363/500000)⟩⟩, ⟨.polynomial 38, [12, 106, 85], ⟨18, true, (38991/125000)⟩⟩, ⟨.polynomial 40, [53, 104, 11], ⟨235, true, (183341/500000)⟩⟩, ⟨.polynomial 84, [105, 11, 10], ⟨258, true, (407761/1000000)⟩⟩, ⟨.polynomial 85, [97, 94, 17], ⟨145, true, (139661/500000)⟩⟩, ⟨.polynomial 47, [18, 91, 46], ⟨156, true, (3987/12500)⟩⟩, ⟨.polynomial 48, [20, 91, 89], ⟨589, true, (83817/250000)⟩⟩, ⟨.polynomial 49, [28, 6], ⟨59, true, (1001/8000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (1001/8000)⟩, ⟨589, true, (83817/250000)⟩, ⟨156, true, (3987/12500)⟩, ⟨145, true, (139661/500000)⟩, ⟨258, true, (407761/1000000)⟩, ⟨235, true, (183341/500000)⟩, ⟨18, true, (38991/125000)⟩, ⟨56, false, (288363/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [38, 62], ⟨234, true, (5257/40000)⟩⟩, ⟨.polynomial 52, [4], ⟨134, false, (360339/500000)⟩⟩, ⟨.polynomial 53, [22], ⟨135, false, (874763/1000000)⟩⟩, ⟨.polynomial 53, [48], ⟨345, false, (298173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [94, 113, 119, 62, 32, 90], ⟨78, false, (156163/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [95, 114, 120, 63, 53, 10], ⟨357, true, (9001/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [96, 115, 121, 64, 53, 10], ⟨578, true, (75873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 24, 49, 34, 121, 40, 102], ⟨169, true, (184869/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (184869/1000000)⟩, ⟨578, true, (75873/500000)⟩, ⟨357, true, (9001/62500)⟩, ⟨78, false, (156163/250000)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (360339/500000)⟩, ⟨234, true, (5257/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨169, true, (184869/1000000)⟩, ⟨578, true, (75873/500000)⟩, ⟨357, true, (9001/62500)⟩, ⟨78, false, (156163/250000)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (360339/500000)⟩, ⟨234, true, (5257/40000)⟩, ⟨59, true, (1001/8000)⟩, ⟨589, true, (83817/250000)⟩, ⟨156, true, (3987/12500)⟩, ⟨145, true, (139661/500000)⟩, ⟨18, true, (38991/125000)⟩, ⟨56, false, (288363/500000)⟩, ⟨45, true, (79637/250000)⟩, ⟨37, true, (85181/250000)⟩, ⟨379, true, (131187/1000000)⟩, ⟨79, true, (148773/1000000)⟩, ⟨146, true, (40963/250000)⟩, ⟨126, true, (122243/1000000)⟩, ⟨47, true, (33137/250000)⟩, ⟨268, true, (13499/125000)⟩, ⟨356, true, (38263/250000)⟩, ⟨69, true, (46819/250000)⟩, ⟨16, true, (15741/125000)⟩, ⟨345, true, (125237/1000000)⟩, ⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨15, true, (116171/1000000)⟩, ⟨36, true, (54717/500000)⟩, ⟨489, true, (63417/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (2787/8000)⟩, ⟨138, true, (59747/200000)⟩, ⟨247, true, (304763/1000000)⟩, ⟨237, true, (315607/1000000)⟩, ⟨56, true, (315313/1000000)⟩, ⟨48, true, (324229/1000000)⟩, ⟨25, true, (22163/62500)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (718101/1000000)⟩, ⟨167, true, (66319/500000)⟩, ⟨367, true, (101977/1000000)⟩, ⟨137, true, (340357/1000000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨17, true, (126017/1000000)⟩, ⟨78, true, (349217/1000000)⟩, ⟨67, true, (129313/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 32, 33, 34, 35, 39, 40, 41, 42, 45, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 69, 72, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [68, 2, 91, 15, 28, 39], ⟨157, true, (46777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [51, 44, 49, 30, 42, 27, 2], ⟨568, true, (47419/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 25, 31, 39, 84, 32], ⟨468, true, (148407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 26, 32, 50, 48, 73], ⟨678, true, (8231/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 83, 95, 24, 94, 35, 78], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [18, 78, 53, 96, 42, 83, 2], ⟨478, true, (139221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [19, 79, 54, 97, 47, 4], ⟨578, true, (15403/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [72, 5, 96, 43, 72], ⟨56, false, (683/1250)⟩⟩]
def state18 : List Endpoint := [⟨56, false, (683/1250)⟩, ⟨578, true, (15403/100000)⟩, ⟨478, true, (139221/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨678, true, (8231/62500)⟩, ⟨468, true, (148407/1000000)⟩, ⟨568, true, (47419/200000)⟩, ⟨157, true, (46777/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [73, 6, 97, 44, 71, 17], ⟨689, false, (13519/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 80, 98, 33, 23, 20, 87], ⟨456, true, (143869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [74, 81, 99, 34, 27, 5, 80], ⟨679, true, (103401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 7, 100, 59, 105, 46, 99], ⟨236, true, (63071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 30, 31, 99, 100, 94, 45], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [72, 84, 34, 32, 47, 89, 7], ⟨467, true, (61733/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [73, 85, 35, 33, 54, 45, 44], ⟨469, true, (350321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [64, 11, 36, 99, 108, 61, 27], ⟨16, true, (32001/250000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (32001/250000)⟩, ⟨469, true, (350321/1000000)⟩, ⟨467, true, (61733/500000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (63071/500000)⟩, ⟨679, true, (103401/1000000)⟩, ⟨456, true, (143869/1000000)⟩, ⟨689, false, (13519/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [21, 26, 97, 38, 20, 71], ⟨456, false, (205961/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 16, 61, 19, 111, 55, 110], ⟨27, true, (194787/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [74, 18, 98, 99, 23, 92], ⟨156, false, (626423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 18, 95, 98, 111, 55, 3], ⟨67, true, (33689/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 19, 96, 99, 57, 61, 32], ⟨78, true, (47481/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 63, 94, 20, 47, 54, 8], ⟨378, true, (147821/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 92, 94, 15, 61, 55, 54], ⟨137, true, (364003/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 93, 95, 16, 45, 10, 103], ⟨367, true, (26003/250000)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (26003/250000)⟩, ⟨137, true, (364003/1000000)⟩, ⟨378, true, (147821/1000000)⟩, ⟨78, true, (47481/125000)⟩, ⟨67, true, (33689/250000)⟩, ⟨156, false, (626423/1000000)⟩, ⟨27, true, (194787/1000000)⟩, ⟨456, false, (205961/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨367, true, (26003/250000)⟩, ⟨137, true, (364003/1000000)⟩, ⟨378, true, (147821/1000000)⟩, ⟨78, true, (47481/125000)⟩, ⟨67, true, (33689/250000)⟩, ⟨27, true, (194787/1000000)⟩, ⟨456, false, (205961/500000)⟩, ⟨16, true, (32001/250000)⟩, ⟨469, true, (350321/1000000)⟩, ⟨467, true, (61733/500000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (63071/500000)⟩, ⟨679, true, (103401/1000000)⟩, ⟨456, true, (143869/1000000)⟩, ⟨689, false, (13519/31250)⟩, ⟨56, false, (683/1250)⟩, ⟨578, true, (15403/100000)⟩, ⟨478, true, (139221/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨678, true, (8231/62500)⟩, ⟨468, true, (148407/1000000)⟩, ⟨568, true, (47419/200000)⟩, ⟨157, true, (46777/500000)⟩, ⟨169, true, (184869/1000000)⟩, ⟨357, true, (9001/62500)⟩, ⟨78, false, (156163/250000)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (360339/500000)⟩, ⟨234, true, (5257/40000)⟩, ⟨59, true, (1001/8000)⟩, ⟨156, true, (3987/12500)⟩, ⟨45, true, (79637/250000)⟩, ⟨379, true, (131187/1000000)⟩, ⟨356, true, (38263/250000)⟩, ⟨345, true, (125237/1000000)⟩, ⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 38, 40, 46, 49, 50, 51, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [39, 55, 57, 16, 31, 56, 23], ⟨167, true, (35963/250000)⟩⟩, ⟨.polynomial 54, [1, 59], ⟨35, true, (351931/500000)⟩⟩, ⟨.polynomial 55, [60, 21], ⟨58, true, (365773/500000)⟩⟩, ⟨.polynomial 56, [72, 15], ⟨249, true, (703251/1000000)⟩⟩, ⟨.polynomial 57, [4, 62], ⟨135, true, (351931/500000)⟩⟩, ⟨.polynomial 0, [10, 81, 75], ⟨25, true, (380787/1000000)⟩⟩, ⟨.polynomial 58, [83, 80, 26], ⟨48, true, (334407/1000000)⟩⟩, ⟨.polynomial 59, [83, 11, 65], ⟨56, true, (80189/250000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (80189/250000)⟩, ⟨48, true, (334407/1000000)⟩, ⟨25, true, (380787/1000000)⟩, ⟨135, true, (351931/500000)⟩, ⟨249, true, (703251/1000000)⟩, ⟨58, true, (365773/500000)⟩, ⟨35, true, (351931/500000)⟩, ⟨167, true, (35963/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [59, 0, 82], ⟨568, false, (462739/1000000)⟩⟩, ⟨.polynomial 61, [16, 83, 65], ⟨18, true, (78501/250000)⟩⟩, ⟨.polynomial 62, [21, 81, 44], ⟨235, true, (186097/500000)⟩⟩, ⟨.polynomial 63, [22, 80, 11], ⟨237, true, (161577/500000)⟩⟩, ⟨.polynomial 87, [84, 83, 25], ⟨245, true, (329869/1000000)⟩⟩, ⟨.polynomial 64, [85, 82, 22], ⟨247, true, (154733/500000)⟩⟩, ⟨.polynomial 66, [38, 47, 71], ⟨359, true, (368203/1000000)⟩⟩, ⟨.polynomial 67, [81, 25, 71], ⟨138, true, (300829/1000000)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (300829/1000000)⟩, ⟨359, true, (368203/1000000)⟩, ⟨247, true, (154733/500000)⟩, ⟨245, true, (329869/1000000)⟩, ⟨237, true, (161577/500000)⟩, ⟨235, true, (186097/500000)⟩, ⟨18, true, (78501/250000)⟩, ⟨568, false, (462739/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [82, 81, 39], ⟨139, true, (370869/1000000)⟩⟩, ⟨.polynomial 88, [81, 78, 39], ⟨145, true, (139777/500000)⟩⟩, ⟨.polynomial 69, [79, 78, 36], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 70, [36, 79, 74], ⟨489, true, (325221/1000000)⟩⟩, ⟨.polynomial 71, [42, 78, 19], ⟨156, true, (165203/500000)⟩⟩, ⟨.polynomial 72, [79, 78, 33], ⟨569, true, (289401/1000000)⟩⟩, ⟨.polynomial 89, [38, 79, 77], ⟨589, true, (34003/100000)⟩⟩, ⟨.polynomial 4, [21, 97, 60, 15, 74], ⟨36, true, (111509/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (111509/1000000)⟩, ⟨589, true, (34003/100000)⟩, ⟨569, true, (289401/1000000)⟩, ⟨156, true, (165203/500000)⟩, ⟨489, true, (325221/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (139777/500000)⟩, ⟨139, true, (370869/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 5, [21, 99, 54, 14, 74], ⟨15, true, (61223/500000)⟩⟩, ⟨.polynomial 8, [104, 61, 23, 98, 74], ⟨38, true, (104433/1000000)⟩⟩, ⟨.polynomial 9, [61, 10, 93, 21, 54], ⟨358, true, (143107/1000000)⟩⟩, ⟨.polynomial 90, [56, 90, 14, 94, 53], ⟨248, true, (143877/1000000)⟩⟩, ⟨.polynomial 91, [96, 91, 95, 10, 54], ⟨148, true, (44069/200000)⟩⟩, ⟨.polynomial 12, [27, 99, 105, 18, 83], ⟨357, true, (145033/1000000)⟩⟩, ⟨.polynomial 92, [28, 93, 62, 3, 81], ⟨345, true, (31673/250000)⟩⟩, ⟨.polynomial 73, [6, 1, 107, 26, 84], ⟨157, true, (2967/31250)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (2967/31250)⟩, ⟨345, true, (31673/250000)⟩, ⟨357, true, (145033/1000000)⟩, ⟨148, true, (44069/200000)⟩, ⟨248, true, (143877/1000000)⟩, ⟨358, true, (143107/1000000)⟩, ⟨38, true, (104433/1000000)⟩, ⟨15, true, (61223/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 93, [30, 90, 108, 66, 47], ⟨357, true, (145851/1000000)⟩⟩, ⟨.polynomial 94, [109, 54, 30, 91, 48], ⟨578, true, (164867/1000000)⟩⟩, ⟨.polynomial 75, [26, 90, 108, 13, 25], ⟨16, true, (32717/250000)⟩⟩, ⟨.polynomial 95, [107, 13, 106, 43, 41], ⟨269, true, (14443/100000)⟩⟩, ⟨.polynomial 96, [24, 96, 22, 69, 80], ⟨279, true, (16039/100000)⟩⟩, ⟨.polynomial 76, [96, 13, 20, 29, 22, 2, 64], ⟨69, true, (202929/1000000)⟩⟩, ⟨.polynomial 77, [96, 12, 38, 35, 5, 112, 63], ⟨356, true, (79537/500000)⟩⟩, ⟨.polynomial 26, [14, 56, 29, 103, 36, 100, 79], ⟨47, true, (27313/200000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (27313/200000)⟩, ⟨356, true, (79537/500000)⟩, ⟨69, true, (202929/1000000)⟩, ⟨279, true, (16039/100000)⟩, ⟨269, true, (14443/100000)⟩, ⟨16, true, (32717/250000)⟩, ⟨578, true, (164867/1000000)⟩, ⟨357, true, (145851/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 80, [119, 19, 29, 5, 34, 106, 93], ⟨126, true, (16379/125000)⟩⟩, ⟨.polynomial 29, [73, 97, 104, 6, 34, 20, 92], ⟨146, true, (10859/62500)⟩⟩, ⟨.polynomial 97, [121, 63, 31, 116, 36, 52, 95], ⟨268, true, (22907/200000)⟩⟩, ⟨.polynomial 98, [110, 7, 15, 108, 116, 51, 57], ⟨234, true, (137289/1000000)⟩⟩, ⟨.polynomial 99, [15, 109, 28, 52, 111, 67, 72], ⟨689, true, (198523/1000000)⟩⟩, ⟨.polynomial 32, [40, 100, 29, 102, 18, 63, 85], ⟨379, true, (66211/500000)⟩⟩, ⟨.polynomial 100, [33, 1, 117, 26, 118, 23, 91], ⟨456, true, (1453/10000)⟩⟩, ⟨.polynomial 82, [23, 51, 47], ⟨37, true, (350277/1000000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (350277/1000000)⟩, ⟨456, true, (1453/10000)⟩, ⟨379, true, (66211/500000)⟩, ⟨689, true, (198523/1000000)⟩, ⟨234, true, (137289/1000000)⟩, ⟨268, true, (22907/200000)⟩, ⟨146, true, (10859/62500)⟩, ⟨126, true, (16379/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨37, true, (350277/1000000)⟩, ⟨456, true, (1453/10000)⟩, ⟨379, true, (66211/500000)⟩, ⟨689, true, (198523/1000000)⟩, ⟨234, true, (137289/1000000)⟩, ⟨268, true, (22907/200000)⟩, ⟨146, true, (10859/62500)⟩, ⟨126, true, (16379/125000)⟩, ⟨47, true, (27313/200000)⟩, ⟨356, true, (79537/500000)⟩, ⟨69, true, (202929/1000000)⟩, ⟨279, true, (16039/100000)⟩, ⟨269, true, (14443/100000)⟩, ⟨16, true, (32717/250000)⟩, ⟨578, true, (164867/1000000)⟩, ⟨357, true, (145851/1000000)⟩, ⟨157, true, (2967/31250)⟩, ⟨345, true, (31673/250000)⟩, ⟨358, true, (143107/1000000)⟩, ⟨38, true, (104433/1000000)⟩, ⟨15, true, (61223/500000)⟩, ⟨36, true, (111509/1000000)⟩, ⟨569, true, (289401/1000000)⟩, ⟨489, true, (325221/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (370869/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨247, true, (154733/500000)⟩, ⟨237, true, (161577/500000)⟩, ⟨56, true, (80189/250000)⟩, ⟨48, true, (334407/1000000)⟩, ⟨25, true, (380787/1000000)⟩, ⟨135, true, (351931/500000)⟩, ⟨249, true, (703251/1000000)⟩, ⟨58, true, (365773/500000)⟩, ⟨35, true, (351931/500000)⟩, ⟨167, true, (35963/250000)⟩, ⟨367, true, (26003/250000)⟩, ⟨137, true, (364003/1000000)⟩, ⟨378, true, (147821/1000000)⟩, ⟨78, true, (47481/125000)⟩, ⟨67, true, (33689/250000)⟩, ⟨56, false, (683/1250)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 26, 28, 29, 31, 32, 34, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 63, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [8, 79, 68], ⟨45, true, (64513/200000)⟩⟩, ⟨.polynomial 38, [14, 78, 61], ⟨18, true, (79217/250000)⟩⟩, ⟨.polynomial 101, [79, 12, 5], ⟨89, true, (123613/250000)⟩⟩, ⟨.polynomial 102, [78, 77, 4], ⟨245, true, (3313/10000)⟩⟩, ⟨.polynomial 85, [72, 69, 20], ⟨145, true, (17559/62500)⟩⟩, ⟨.polynomial 47, [21, 67, 41], ⟨156, true, (82949/250000)⟩⟩, ⟨.polynomial 48, [20, 67, 65], ⟨589, true, (350867/1000000)⟩⟩, ⟨.polynomial 49, [29, 49], ⟨59, true, (134827/1000000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (134827/1000000)⟩, ⟨589, true, (350867/1000000)⟩, ⟨156, true, (82949/250000)⟩, ⟨145, true, (17559/62500)⟩, ⟨245, true, (3313/10000)⟩, ⟨89, true, (123613/250000)⟩, ⟨18, true, (79217/250000)⟩, ⟨45, true, (64513/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [3], ⟨134, false, (44941/62500)⟩⟩, ⟨.polynomial 53, [26], ⟨135, false, (218327/250000)⟩⟩, ⟨.polynomial 53, [42], ⟨345, false, (148069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 20, 40, 32, 89, 36, 74], ⟨169, true, (194687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 27, 91, 12, 32, 44], ⟨157, true, (47529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 28, 92, 13, 91, 38, 76], ⟨179, true, (122483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [57, 51, 55, 35, 48, 32, 28], ⟨568, true, (244481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 84, 25, 36, 45, 86, 38], ⟨468, true, (75599/500000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (75599/500000)⟩, ⟨568, true, (244481/1000000)⟩, ⟨179, true, (122483/1000000)⟩, ⟨157, true, (47529/500000)⟩, ⟨169, true, (194687/1000000)⟩, ⟨345, false, (148069/500000)⟩, ⟨135, false, (218327/250000)⟩, ⟨134, false, (44941/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 85, 26, 37, 56, 55, 75], ⟨678, true, (27701/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [59, 79, 58, 96, 52, 26], ⟨357, true, (36719/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 80, 59, 97, 48, 85, 2], ⟨478, true, (71997/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [61, 81, 60, 98, 53, 4], ⟨578, true, (41531/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 5, 97, 49, 76], ⟨56, false, (269507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 6, 98, 50, 76, 14], ⟨689, false, (42551/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 2, 62, 101, 78], ⟨78, false, (617371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 100, 64, 105, 51, 99], ⟨236, true, (12767/100000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (12767/100000)⟩, ⟨78, false, (617371/1000000)⟩, ⟨689, false, (42551/100000)⟩, ⟨56, false, (269507/500000)⟩, ⟨578, true, (41531/250000)⟩, ⟨478, true, (71997/500000)⟩, ⟨357, true, (36719/250000)⟩, ⟨678, true, (27701/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 30, 31, 99, 100, 95, 50], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 85, 30, 32, 52, 90, 6], ⟨467, true, (7827/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [77, 86, 31, 33, 59, 50, 49], ⟨469, true, (354497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [78, 87, 32, 34, 38, 13, 86], ⟨679, true, (104593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [78, 31, 40, 33, 24, 95, 94], ⟨456, true, (73487/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [19, 23, 99, 38, 18, 77], ⟨456, false, (10171/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 24, 100, 39, 20], ⟨156, false, (310617/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 18, 69, 13, 113, 62, 112], ⟨27, true, (26619/125000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (26619/125000)⟩, ⟨156, false, (310617/500000)⟩, ⟨456, false, (10171/25000)⟩, ⟨456, true, (73487/500000)⟩, ⟨679, true, (104593/1000000)⟩, ⟨469, true, (354497/1000000)⟩, ⟨467, true, (7827/62500)⟩, ⟨368, true, (115051/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨27, true, (26619/125000)⟩, ⟨156, false, (310617/500000)⟩, ⟨456, false, (10171/25000)⟩, ⟨456, true, (73487/500000)⟩, ⟨679, true, (104593/1000000)⟩, ⟨469, true, (354497/1000000)⟩, ⟨467, true, (7827/62500)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (12767/100000)⟩, ⟨78, false, (617371/1000000)⟩, ⟨689, false, (42551/100000)⟩, ⟨56, false, (269507/500000)⟩, ⟨578, true, (41531/250000)⟩, ⟨478, true, (71997/500000)⟩, ⟨357, true, (36719/250000)⟩, ⟨678, true, (27701/200000)⟩, ⟨468, true, (75599/500000)⟩, ⟨568, true, (244481/1000000)⟩, ⟨179, true, (122483/1000000)⟩, ⟨157, true, (47529/500000)⟩, ⟨169, true, (194687/1000000)⟩, ⟨345, false, (148069/500000)⟩, ⟨135, false, (218327/250000)⟩, ⟨134, false, (44941/62500)⟩, ⟨59, true, (134827/1000000)⟩, ⟨156, true, (82949/250000)⟩, ⟨89, true, (123613/250000)⟩, ⟨18, true, (79217/250000)⟩, ⟨45, true, (64513/200000)⟩, ⟨379, true, (66211/500000)⟩, ⟨234, true, (137289/1000000)⟩, ⟨356, true, (79537/500000)⟩, ⟨16, true, (32717/250000)⟩, ⟨345, true, (31673/250000)⟩, ⟨358, true, (143107/1000000)⟩, ⟨38, true, (104433/1000000)⟩, ⟨489, true, (325221/1000000)⟩, ⟨139, true, (370869/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨56, true, (80189/250000)⟩, ⟨48, true, (334407/1000000)⟩, ⟨135, true, (351931/500000)⟩, ⟨58, true, (365773/500000)⟩, ⟨167, true, (35963/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨347, false, (1216205865889/2761000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 34, 36, 41, 45, 49, 50, 51, 55, 57, 58, 61, 62, 64, 66, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 19, 66, 68, 80, 39, 32], ⟨67, true, (17013/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 20, 67, 69, 41, 43, 28], ⟨78, true, (38707/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 45, 65, 21, 36, 40, 9], ⟨378, true, (74679/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 63, 65, 15, 44, 41, 40], ⟨137, true, (185929/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 64, 66, 16, 35, 11, 73], ⟨367, true, (104851/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 65, 67, 17, 30, 66, 25], ⟨167, true, (149543/1000000)⟩⟩, ⟨.polynomial 103, [42, 54], ⟨148, true, (112883/500000)⟩⟩, ⟨.polynomial 54, [2, 70], ⟨35, true, (704701/1000000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (704701/1000000)⟩, ⟨148, true, (112883/500000)⟩, ⟨167, true, (149543/1000000)⟩, ⟨367, true, (104851/1000000)⟩, ⟨137, true, (185929/500000)⟩, ⟨378, true, (74679/500000)⟩, ⟨78, true, (38707/100000)⟩, ⟨67, true, (17013/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [71, 23], ⟨58, true, (147671/200000)⟩⟩, ⟨.polynomial 56, [81, 13], ⟨249, true, (704443/1000000)⟩⟩, ⟨.polynomial 57, [5, 73], ⟨135, true, (704701/1000000)⟩⟩, ⟨.polynomial 0, [11, 90, 84], ⟨25, true, (49869/125000)⟩⟩, ⟨.polynomial 58, [92, 89, 28], ⟨48, true, (168599/500000)⟩⟩, ⟨.polynomial 59, [92, 12, 76], ⟨56, true, (40263/125000)⟩⟩, ⟨.polynomial 60, [71, 0, 91], ⟨568, false, (461391/1000000)⟩⟩, ⟨.polynomial 62, [23, 89, 46], ⟨235, true, (11867/31250)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (11867/31250)⟩, ⟨568, false, (461391/1000000)⟩, ⟨56, true, (40263/125000)⟩, ⟨48, true, (168599/500000)⟩, ⟨25, true, (49869/125000)⟩, ⟨135, true, (704701/1000000)⟩, ⟨249, true, (704443/1000000)⟩, ⟨58, true, (147671/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [24, 88, 11], ⟨237, true, (325521/1000000)⟩⟩, ⟨.polynomial 87, [92, 91, 20], ⟨245, true, (166487/500000)⟩⟩, ⟨.polynomial 64, [93, 90, 24], ⟨247, true, (4863/15625)⟩⟩, ⟨.polynomial 66, [33, 48, 81], ⟨359, true, (186149/500000)⟩⟩, ⟨.polynomial 67, [90, 27, 81], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 68, [91, 90, 41], ⟨139, true, (380687/1000000)⟩⟩, ⟨.polynomial 69, [88, 87, 40], ⟨149, true, (308483/1000000)⟩⟩, ⟨.polynomial 70, [36, 88, 83], ⟨489, true, (164997/500000)⟩⟩]
def state33 : List Endpoint := [⟨489, true, (164997/500000)⟩, ⟨149, true, (308483/1000000)⟩, ⟨139, true, (380687/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨359, true, (186149/500000)⟩, ⟨247, true, (4863/15625)⟩, ⟨245, true, (166487/500000)⟩, ⟨237, true, (325521/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [43, 87, 18], ⟨156, true, (337601/1000000)⟩⟩, ⟨.polynomial 72, [88, 87, 29], ⟨569, true, (290593/1000000)⟩⟩, ⟨.polynomial 89, [38, 88, 86], ⟨589, true, (88031/250000)⟩⟩, ⟨.polynomial 4, [19, 104, 62, 13, 84], ⟨36, true, (2263/20000)⟩⟩, ⟨.polynomial 5, [19, 106, 52, 55, 84], ⟨15, true, (25417/200000)⟩⟩, ⟨.polynomial 8, [111, 63, 21, 105, 84], ⟨38, true, (104711/1000000)⟩⟩, ⟨.polynomial 9, [63, 9, 101, 19, 53], ⟨358, true, (72093/500000)⟩⟩, ⟨.polynomial 90, [61, 98, 13, 102, 52], ⟨248, true, (73841/500000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (73841/500000)⟩, ⟨358, true, (72093/500000)⟩, ⟨38, true, (104711/1000000)⟩, ⟨15, true, (25417/200000)⟩, ⟨36, true, (2263/20000)⟩, ⟨589, true, (88031/250000)⟩, ⟨569, true, (290593/1000000)⟩, ⟨156, true, (337601/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [24, 99, 60, 1, 89], ⟨345, true, (63917/500000)⟩⟩, ⟨.polynomial 73, [4, 47, 112, 22, 92], ⟨157, true, (96067/1000000)⟩⟩, ⟨.polynomial 93, [26, 97, 113, 65, 45], ⟨357, true, (149033/1000000)⟩⟩, ⟨.polynomial 94, [114, 52, 26, 98, 46], ⟨578, true, (6783/40000)⟩⟩, ⟨.polynomial 75, [22, 97, 113, 11, 21], ⟨16, true, (132973/1000000)⟩⟩, ⟨.polynomial 95, [112, 11, 111, 42, 39], ⟨269, true, (147461/1000000)⟩⟩, ⟨.polynomial 96, [21, 103, 19, 67, 88], ⟨279, true, (10143/62500)⟩⟩, ⟨.polynomial 76, [103, 11, 17, 25, 19, 2, 61], ⟨69, true, (104573/500000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (104573/500000)⟩, ⟨279, true, (10143/62500)⟩, ⟨269, true, (147461/1000000)⟩, ⟨16, true, (132973/1000000)⟩, ⟨578, true, (6783/40000)⟩, ⟨357, true, (149033/1000000)⟩, ⟨157, true, (96067/1000000)⟩, ⟨345, true, (63917/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨69, true, (104573/500000)⟩, ⟨279, true, (10143/62500)⟩, ⟨269, true, (147461/1000000)⟩, ⟨16, true, (132973/1000000)⟩, ⟨578, true, (6783/40000)⟩, ⟨357, true, (149033/1000000)⟩, ⟨157, true, (96067/1000000)⟩, ⟨345, true, (63917/500000)⟩, ⟨248, true, (73841/500000)⟩, ⟨358, true, (72093/500000)⟩, ⟨38, true, (104711/1000000)⟩, ⟨15, true, (25417/200000)⟩, ⟨36, true, (2263/20000)⟩, ⟨589, true, (88031/250000)⟩, ⟨569, true, (290593/1000000)⟩, ⟨156, true, (337601/1000000)⟩, ⟨489, true, (164997/500000)⟩, ⟨149, true, (308483/1000000)⟩, ⟨139, true, (380687/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨247, true, (4863/15625)⟩, ⟨245, true, (166487/500000)⟩, ⟨237, true, (325521/1000000)⟩, ⟨235, true, (11867/31250)⟩, ⟨56, true, (40263/125000)⟩, ⟨48, true, (168599/500000)⟩, ⟨25, true, (49869/125000)⟩, ⟨135, true, (704701/1000000)⟩, ⟨249, true, (704443/1000000)⟩, ⟨58, true, (147671/200000)⟩, ⟨35, true, (704701/1000000)⟩, ⟨148, true, (112883/500000)⟩, ⟨167, true, (149543/1000000)⟩, ⟨367, true, (104851/1000000)⟩, ⟨137, true, (185929/500000)⟩, ⟨378, true, (74679/500000)⟩, ⟨78, true, (38707/100000)⟩, ⟨469, true, (354497/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (12767/100000)⟩, ⟨78, false, (617371/1000000)⟩, ⟨689, false, (42551/100000)⟩, ⟨56, false, (269507/500000)⟩, ⟨478, true, (71997/500000)⟩, ⟨568, true, (244481/1000000)⟩, ⟨179, true, (122483/1000000)⟩, ⟨169, true, (194687/1000000)⟩, ⟨134, false, (44941/62500)⟩, ⟨89, true, (123613/250000)⟩, ⟨18, true, (79217/250000)⟩, ⟨45, true, (64513/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45, 47, 48, 49, 50, 51, 53, 57, 58, 60, 63, 66, 67, 68, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [68, 10, 33, 29, 5, 82, 40], ⟨356, true, (163621/1000000)⟩⟩, ⟨.polynomial 24, [9, 75, 17, 40, 29, 39, 57], ⟨346, true, (156203/1000000)⟩⟩, ⟨.polynomial 26, [13, 45, 51, 75, 31, 73, 55], ⟨47, true, (2174/15625)⟩⟩, ⟨.polynomial 80, [90, 18, 26, 6, 29, 78, 67], ⟨126, true, (67881/500000)⟩⟩, ⟨.polynomial 29, [54, 70, 76, 7, 29, 19, 66], ⟨146, true, (178213/1000000)⟩⟩, ⟨.polynomial 97, [92, 49, 28, 87, 31, 43, 69], ⟨268, true, (593/5000)⟩⟩, ⟨.polynomial 98, [82, 8, 14, 80, 87, 43, 47], ⟨234, true, (70993/500000)⟩⟩, ⟨.polynomial 99, [38, 81, 26, 44, 83, 53, 54], ⟨689, true, (101399/500000)⟩⟩]
def state36 : List Endpoint := [⟨689, true, (101399/500000)⟩, ⟨234, true, (70993/500000)⟩, ⟨268, true, (593/5000)⟩, ⟨146, true, (178213/1000000)⟩, ⟨126, true, (67881/500000)⟩, ⟨47, true, (2174/15625)⟩, ⟨346, true, (156203/1000000)⟩, ⟨356, true, (163621/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [35, 73, 27, 75, 17, 53, 61], ⟨379, true, (1063/8000)⟩⟩, ⟨.polynomial 33, [33, 74, 77, 57, 93, 1, 61], ⟨67, true, (137091/1000000)⟩⟩, ⟨.polynomial 100, [31, 2, 89, 26, 90, 23, 66], ⟨456, true, (149417/1000000)⟩⟩, ⟨.polynomial 82, [23, 1, 44], ⟨37, true, (88773/250000)⟩⟩, ⟨.polynomial 35, [9, 96, 85], ⟨45, true, (20321/62500)⟩⟩, ⟨.polynomial 36, [97, 3, 81], ⟨56, true, (323091/1000000)⟩⟩, ⟨.polynomial 83, [0, 76, 96], ⟨568, false, (115101/250000)⟩⟩, ⟨.polynomial 38, [18, 97, 81], ⟨18, true, (318973/1000000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (318973/1000000)⟩, ⟨568, false, (115101/250000)⟩, ⟨56, true, (323091/1000000)⟩, ⟨45, true, (20321/62500)⟩, ⟨37, true, (88773/250000)⟩, ⟨456, true, (149417/1000000)⟩, ⟨67, true, (137091/1000000)⟩, ⟨379, true, (1063/8000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 101, [98, 16, 8], ⟨89, true, (31559/62500)⟩⟩, ⟨.polynomial 102, [97, 96, 6], ⟨245, true, (335417/1000000)⟩⟩, ⟨.polynomial 104, [16, 93, 13], ⟨134, true, (53427/125000)⟩⟩, ⟨.polynomial 85, [92, 90, 25], ⟨145, true, (282067/1000000)⟩⟩, ⟨.polynomial 47, [26, 88, 52], ⟨156, true, (33861/100000)⟩⟩, ⟨.polynomial 48, [25, 88, 86], ⟨589, true, (14223/40000)⟩⟩, ⟨.polynomial 49, [36, 64], ⟨59, true, (3437/25000)⟩⟩, ⟨.polynomial 52, [3], ⟨134, false, (717933/1000000)⟩⟩]
def state38 : List Endpoint := [⟨134, false, (717933/1000000)⟩, ⟨59, true, (3437/25000)⟩, ⟨589, true, (14223/40000)⟩, ⟨156, true, (33861/100000)⟩, ⟨145, true, (282067/1000000)⟩, ⟨134, true, (53427/125000)⟩, ⟨245, true, (335417/1000000)⟩, ⟨89, true, (31559/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [5], ⟨145, false, (71573/125000)⟩⟩, ⟨.polynomial 53, [32], ⟨135, false, (436083/500000)⟩⟩, ⟨.polynomial 53, [53], ⟨345, false, (295299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 26, 13, 39, 110, 45, 96], ⟨169, true, (99523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [92, 33, 112, 16, 39, 55], ⟨157, true, (4819/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 34, 113, 17, 112, 47, 98], ⟨179, true, (30881/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [81, 63, 20, 42, 59, 39, 34], ⟨568, true, (124007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [94, 105, 31, 43, 56, 107, 47], ⟨468, true, (7631/50000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (7631/50000)⟩, ⟨568, true, (124007/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨157, true, (4819/50000)⟩, ⟨169, true, (99523/500000)⟩, ⟨345, false, (295299/1000000)⟩, ⟨135, false, (436083/500000)⟩, ⟨145, false, (71573/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (7631/50000)⟩, ⟨568, true, (124007/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨157, true, (4819/50000)⟩, ⟨169, true, (99523/500000)⟩, ⟨345, false, (295299/1000000)⟩, ⟨135, false, (436083/500000)⟩, ⟨145, false, (71573/125000)⟩, ⟨134, false, (717933/1000000)⟩, ⟨59, true, (3437/25000)⟩, ⟨589, true, (14223/40000)⟩, ⟨156, true, (33861/100000)⟩, ⟨245, true, (335417/1000000)⟩, ⟨89, true, (31559/62500)⟩, ⟨18, true, (318973/1000000)⟩, ⟨568, false, (115101/250000)⟩, ⟨56, true, (323091/1000000)⟩, ⟨45, true, (20321/62500)⟩, ⟨67, true, (137091/1000000)⟩, ⟨379, true, (1063/8000)⟩, ⟨234, true, (70993/500000)⟩, ⟨268, true, (593/5000)⟩, ⟨146, true, (178213/1000000)⟩, ⟨126, true, (67881/500000)⟩, ⟨356, true, (163621/1000000)⟩, ⟨69, true, (104573/500000)⟩, ⟨279, true, (10143/62500)⟩, ⟨345, true, (63917/500000)⟩, ⟨358, true, (72093/500000)⟩, ⟨36, true, (2263/20000)⟩, ⟨489, true, (164997/500000)⟩, ⟨149, true, (308483/1000000)⟩, ⟨139, true, (380687/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨247, true, (4863/15625)⟩, ⟨237, true, (325521/1000000)⟩, ⟨48, true, (168599/500000)⟩, ⟨25, true, (49869/125000)⟩, ⟨135, true, (704701/1000000)⟩, ⟨249, true, (704443/1000000)⟩, ⟨58, true, (147671/200000)⟩, ⟨35, true, (704701/1000000)⟩, ⟨167, true, (149543/1000000)⟩, ⟨137, true, (185929/500000)⟩, ⟨378, true, (74679/500000)⟩, ⟨78, true, (38707/100000)⟩, ⟨56, false, (269507/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 31, 32, 33, 39, 41, 44, 48, 49, 50, 51, 52, 54, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [59, 70, 25, 29, 45, 44, 61], ⟨678, true, (140111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 65, 19, 81, 42, 25], ⟨357, true, (149817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 66, 20, 82, 38, 70, 2], ⟨478, true, (145419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [49, 67, 21, 83, 43, 4], ⟨578, true, (34037/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [62, 5, 82, 20, 62], ⟨56, false, (535481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [63, 6, 83, 21, 62, 15], ⟨689, false, (16907/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [64, 2, 51, 86, 64], ⟨78, false, (61331/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 85, 25, 90, 42, 84], ⟨236, true, (64129/500000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (64129/500000)⟩, ⟨78, false, (61331/100000)⟩, ⟨689, false, (16907/40000)⟩, ⟨56, false, (535481/1000000)⟩, ⟨578, true, (34037/200000)⟩, ⟨478, true, (145419/1000000)⟩, ⟨357, true, (149817/1000000)⟩, ⟨678, true, (140111/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 30, 31, 84, 85, 80, 41], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 71, 30, 32, 43, 76, 6], ⟨467, true, (1968/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [63, 72, 31, 33, 49, 41, 40], ⟨469, true, (17813/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [64, 73, 32, 34, 37, 13, 72], ⟨679, true, (52549/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 23, 83, 36, 17, 19], ⟨456, false, (100969/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 24, 84, 37, 19], ⟨156, false, (123109/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 17, 57, 12, 97, 51, 96], ⟨27, true, (111723/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 18, 82, 84, 51, 55, 29], ⟨78, true, (390157/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (390157/1000000)⟩, ⟨27, true, (111723/500000)⟩, ⟨156, false, (123109/200000)⟩, ⟨456, false, (100969/250000)⟩, ⟨679, true, (52549/500000)⟩, ⟨469, true, (17813/50000)⟩, ⟨467, true, (1968/15625)⟩, ⟨368, true, (4603/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 58, 80, 19, 44, 49, 7], ⟨378, true, (30049/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 78, 80, 13, 55, 50, 49], ⟨137, true, (46867/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 79, 81, 14, 42, 9, 88], ⟨367, true, (52733/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [67, 80, 82, 15, 30, 81, 23], ⟨167, true, (15213/100000)⟩⟩, ⟨.polynomial 103, [50, 71], ⟨148, true, (5727/25000)⟩⟩, ⟨.polynomial 54, [2, 85], ⟨35, true, (176329/250000)⟩⟩, ⟨.polynomial 55, [86, 21], ⟨58, true, (739961/1000000)⟩⟩, ⟨.polynomial 56, [96, 11], ⟨249, true, (176237/250000)⟩⟩]
def state42 : List Endpoint := [⟨249, true, (176237/250000)⟩, ⟨58, true, (739961/1000000)⟩, ⟨35, true, (176329/250000)⟩, ⟨148, true, (5727/25000)⟩, ⟨167, true, (15213/100000)⟩, ⟨367, true, (52733/500000)⟩, ⟨137, true, (46867/125000)⟩, ⟨378, true, (30049/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [5, 88], ⟨135, true, (176329/250000)⟩⟩, ⟨.polynomial 0, [10, 105, 99], ⟨25, true, (204723/500000)⟩⟩, ⟨.polynomial 58, [107, 104, 26], ⟨48, true, (16931/50000)⟩⟩, ⟨.polynomial 62, [19, 102, 51], ⟨235, true, (384879/1000000)⟩⟩, ⟨.polynomial 63, [20, 101, 9], ⟨237, true, (81681/250000)⟩⟩, ⟨.polynomial 64, [105, 102, 19], ⟨247, true, (19497/62500)⟩⟩, ⟨.polynomial 105, [103, 51, 29], ⟨278, true, (351711/1000000)⟩⟩, ⟨.polynomial 66, [29, 50, 94], ⟨359, true, (93923/250000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (93923/250000)⟩, ⟨278, true, (351711/1000000)⟩, ⟨247, true, (19497/62500)⟩, ⟨237, true, (81681/250000)⟩, ⟨235, true, (384879/1000000)⟩, ⟨48, true, (16931/50000)⟩, ⟨25, true, (204723/500000)⟩, ⟨135, true, (176329/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨359, true, (93923/250000)⟩, ⟨278, true, (351711/1000000)⟩, ⟨247, true, (19497/62500)⟩, ⟨237, true, (81681/250000)⟩, ⟨235, true, (384879/1000000)⟩, ⟨48, true, (16931/50000)⟩, ⟨25, true, (204723/500000)⟩, ⟨135, true, (176329/250000)⟩, ⟨249, true, (176237/250000)⟩, ⟨58, true, (739961/1000000)⟩, ⟨35, true, (176329/250000)⟩, ⟨148, true, (5727/25000)⟩, ⟨167, true, (15213/100000)⟩, ⟨367, true, (52733/500000)⟩, ⟨137, true, (46867/125000)⟩, ⟨378, true, (30049/200000)⟩, ⟨78, true, (390157/1000000)⟩, ⟨456, false, (100969/250000)⟩, ⟨679, true, (52549/500000)⟩, ⟨469, true, (17813/50000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (64129/500000)⟩, ⟨78, false, (61331/100000)⟩, ⟨689, false, (16907/40000)⟩, ⟨56, false, (535481/1000000)⟩, ⟨578, true, (34037/200000)⟩, ⟨478, true, (145419/1000000)⟩, ⟨357, true, (149817/1000000)⟩, ⟨568, true, (124007/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨157, true, (4819/50000)⟩, ⟨169, true, (99523/500000)⟩, ⟨345, false, (295299/1000000)⟩, ⟨135, false, (436083/500000)⟩, ⟨134, false, (717933/1000000)⟩, ⟨59, true, (3437/25000)⟩, ⟨245, true, (335417/1000000)⟩, ⟨89, true, (31559/62500)⟩, ⟨18, true, (318973/1000000)⟩, ⟨568, false, (115101/250000)⟩, ⟨56, true, (323091/1000000)⟩, ⟨45, true, (20321/62500)⟩, ⟨234, true, (70993/500000)⟩, ⟨356, true, (163621/1000000)⟩, ⟨345, true, (63917/500000)⟩, ⟨358, true, (72093/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 40, 41, 44, 45, 46, 47, 48, 49, 52, 56, 59, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [70, 20, 61], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 68, [71, 70, 32], ⟨139, true, (192523/500000)⟩⟩, ⟨.polynomial 69, [68, 67, 31], ⟨149, true, (77381/250000)⟩⟩, ⟨.polynomial 70, [29, 68, 63], ⟨489, true, (331419/1000000)⟩⟩, ⟨.polynomial 71, [34, 67, 16], ⟨156, true, (34151/100000)⟩⟩, ⟨.polynomial 72, [68, 67, 23], ⟨569, true, (145549/500000)⟩⟩, ⟨.polynomial 89, [31, 68, 66], ⟨589, true, (71237/200000)⟩⟩, ⟨.polynomial 5, [16, 85, 42, 45, 63], ⟨15, true, (4017/31250)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (4017/31250)⟩, ⟨589, true, (71237/200000)⟩, ⟨569, true, (145549/500000)⟩, ⟨156, true, (34151/100000)⟩, ⟨489, true, (331419/1000000)⟩, ⟨149, true, (77381/250000)⟩, ⟨139, true, (192523/500000)⟩, ⟨138, true, (12043/40000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 8, [90, 53, 18, 84, 63], ⟨38, true, (2623/25000)⟩⟩, ⟨.polynomial 9, [53, 8, 80, 16, 43], ⟨358, true, (72487/500000)⟩⟩, ⟨.polynomial 90, [52, 77, 46, 81, 42], ⟨248, true, (3007/20000)⟩⟩, ⟨.polynomial 92, [21, 78, 52, 1, 68], ⟨345, true, (25723/200000)⟩⟩, ⟨.polynomial 73, [4, 39, 91, 19, 71], ⟨157, true, (12101/125000)⟩⟩, ⟨.polynomial 93, [23, 76, 92, 56, 37], ⟨357, true, (150913/1000000)⟩⟩, ⟨.polynomial 94, [93, 42, 23, 77, 38], ⟨578, true, (171587/1000000)⟩⟩, ⟨.polynomial 106, [55, 35, 92, 58, 54], ⟨36, true, (22761/200000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (22761/200000)⟩, ⟨578, true, (171587/1000000)⟩, ⟨357, true, (150913/1000000)⟩, ⟨157, true, (12101/125000)⟩, ⟨345, true, (25723/200000)⟩, ⟨248, true, (3007/20000)⟩, ⟨358, true, (72487/500000)⟩, ⟨38, true, (2623/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 75, [56, 77, 93, 11, 55], ⟨16, true, (134247/1000000)⟩⟩, ⟨.polynomial 95, [92, 11, 91, 36, 34], ⟨269, true, (74533/500000)⟩⟩, ⟨.polynomial 17, [20, 78, 19, 83, 67], ⟨279, true, (20411/125000)⟩⟩, ⟨.polynomial 76, [83, 3, 17, 59, 19, 2, 52], ⟨69, true, (106301/500000)⟩⟩, ⟨.polynomial 77, [83, 11, 33, 29, 6, 97, 42], ⟨356, true, (83019/500000)⟩⟩, ⟨.polynomial 24, [10, 90, 17, 42, 29, 41, 72], ⟨346, true, (78501/500000)⟩⟩, ⟨.polynomial 26, [14, 48, 60, 90, 31, 88, 70], ⟨47, true, (140019/1000000)⟩⟩, ⟨.polynomial 80, [105, 18, 27, 6, 29, 93, 82], ⟨126, true, (138629/1000000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (138629/1000000)⟩, ⟨47, true, (140019/1000000)⟩, ⟨346, true, (78501/500000)⟩, ⟨356, true, (83019/500000)⟩, ⟨69, true, (106301/500000)⟩, ⟨279, true, (20411/125000)⟩, ⟨269, true, (74533/500000)⟩, ⟨16, true, (134247/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 29, [65, 85, 91, 7, 29, 19, 81], ⟨146, true, (180679/1000000)⟩⟩, ⟨.polynomial 97, [107, 53, 29, 102, 31, 45, 84], ⟨268, true, (120909/1000000)⟩⟩, ⟨.polynomial 98, [97, 8, 15, 95, 102, 45, 49], ⟨234, true, (72133/500000)⟩⟩, ⟨.polynomial 99, [38, 96, 26, 46, 98, 58, 61], ⟨689, true, (204861/1000000)⟩⟩, ⟨.polynomial 32, [35, 88, 27, 90, 18, 57, 76], ⟨379, true, (133241/1000000)⟩⟩, ⟨.polynomial 33, [69, 89, 92, 66, 108, 1, 76], ⟨67, true, (4341/31250)⟩⟩, ⟨.polynomial 100, [66, 2, 104, 26, 105, 23, 81], ⟨456, true, (75677/500000)⟩⟩, ⟨.polynomial 82, [15, 1, 44], ⟨37, true, (358183/1000000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (358183/1000000)⟩, ⟨456, true, (75677/500000)⟩, ⟨67, true, (4341/31250)⟩, ⟨379, true, (133241/1000000)⟩, ⟨689, true, (204861/1000000)⟩, ⟨234, true, (72133/500000)⟩, ⟨268, true, (120909/1000000)⟩, ⟨146, true, (180679/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨37, true, (358183/1000000)⟩, ⟨456, true, (75677/500000)⟩, ⟨67, true, (4341/31250)⟩, ⟨379, true, (133241/1000000)⟩, ⟨689, true, (204861/1000000)⟩, ⟨234, true, (72133/500000)⟩, ⟨268, true, (120909/1000000)⟩, ⟨146, true, (180679/1000000)⟩, ⟨126, true, (138629/1000000)⟩, ⟨47, true, (140019/1000000)⟩, ⟨346, true, (78501/500000)⟩, ⟨356, true, (83019/500000)⟩, ⟨69, true, (106301/500000)⟩, ⟨279, true, (20411/125000)⟩, ⟨16, true, (134247/1000000)⟩, ⟨36, true, (22761/200000)⟩, ⟨578, true, (171587/1000000)⟩, ⟨357, true, (150913/1000000)⟩, ⟨157, true, (12101/125000)⟩, ⟨345, true, (25723/200000)⟩, ⟨358, true, (72487/500000)⟩, ⟨15, true, (4017/31250)⟩, ⟨569, true, (145549/500000)⟩, ⟨489, true, (331419/1000000)⟩, ⟨149, true, (77381/250000)⟩, ⟨139, true, (192523/500000)⟩, ⟨138, true, (12043/40000)⟩, ⟨247, true, (19497/62500)⟩, ⟨237, true, (81681/250000)⟩, ⟨48, true, (16931/50000)⟩, ⟨25, true, (204723/500000)⟩, ⟨135, true, (176329/250000)⟩, ⟨249, true, (176237/250000)⟩, ⟨58, true, (739961/1000000)⟩, ⟨35, true, (176329/250000)⟩, ⟨167, true, (15213/100000)⟩, ⟨367, true, (52733/500000)⟩, ⟨137, true, (46867/125000)⟩, ⟨378, true, (30049/200000)⟩, ⟨78, true, (390157/1000000)⟩, ⟨56, false, (535481/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 56, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [9, 74, 63], ⟨45, true, (326019/1000000)⟩⟩, ⟨.polynomial 36, [75, 3, 59], ⟨56, true, (20307/62500)⟩⟩, ⟨.polynomial 83, [0, 54, 74], ⟨568, false, (458583/1000000)⟩⟩, ⟨.polynomial 38, [17, 75, 59], ⟨18, true, (320247/1000000)⟩⟩, ⟨.polynomial 101, [76, 16, 8], ⟨89, true, (510463/1000000)⟩⟩, ⟨.polynomial 102, [75, 74, 6], ⟨245, true, (168677/500000)⟩⟩, ⟨.polynomial 104, [16, 71, 13], ⟨134, true, (430681/1000000)⟩⟩, ⟨.polynomial 85, [70, 68, 25], ⟨145, true, (35351/125000)⟩⟩]
def state48 : List Endpoint := [⟨145, true, (35351/125000)⟩, ⟨134, true, (430681/1000000)⟩, ⟨245, true, (168677/500000)⟩, ⟨89, true, (510463/1000000)⟩, ⟨18, true, (320247/1000000)⟩, ⟨568, false, (458583/1000000)⟩, ⟨56, true, (20307/62500)⟩, ⟨45, true, (326019/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [26, 66, 43], ⟨156, true, (170969/500000)⟩⟩, ⟨.polynomial 48, [25, 66, 64], ⟨589, true, (357587/1000000)⟩⟩, ⟨.polynomial 49, [32, 50], ⟨59, true, (5549/40000)⟩⟩, ⟨.polynomial 52, [3], ⟨134, false, (89649/125000)⟩⟩, ⟨.polynomial 52, [5], ⟨145, false, (569319/1000000)⟩⟩, ⟨.polynomial 53, [32], ⟨135, false, (174277/200000)⟩⟩, ⟨.polynomial 53, [45], ⟨345, false, (73671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 26, 13, 30, 88, 40, 74], ⟨169, true, (10063/50000)⟩⟩]
def state49 : List Endpoint := [⟨169, true, (10063/50000)⟩, ⟨345, false, (73671/250000)⟩, ⟨135, false, (174277/200000)⟩, ⟨145, false, (569319/1000000)⟩, ⟨134, false, (89649/125000)⟩, ⟨59, true, (5549/40000)⟩, ⟨589, true, (357587/1000000)⟩, ⟨156, true, (170969/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 33, 90, 16, 37, 47], ⟨157, true, (96969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 34, 91, 17, 90, 42, 76], ⟨179, true, (123987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [59, 54, 20, 33, 51, 38, 34], ⟨568, true, (24977/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 83, 31, 34, 48, 85, 42], ⟨468, true, (153161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 84, 32, 35, 59, 58, 75], ⟨678, true, (70459/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 79, 23, 95, 55, 32], ⟨357, true, (37833/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 80, 24, 96, 51, 84, 2], ⟨478, true, (73053/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [63, 81, 25, 97, 56, 4], ⟨578, true, (42973/250000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (42973/250000)⟩, ⟨478, true, (73053/500000)⟩, ⟨357, true, (37833/250000)⟩, ⟨678, true, (70459/500000)⟩, ⟨468, true, (153161/1000000)⟩, ⟨568, true, (24977/100000)⟩, ⟨179, true, (123987/1000000)⟩, ⟨157, true, (96969/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 5, 96, 22, 76], ⟨56, false, (21349/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 6, 97, 23, 76, 15], ⟨689, false, (420641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 2, 65, 100, 78], ⟨78, false, (611603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 99, 29, 104, 55, 98], ⟨236, true, (128539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 35, 36, 98, 99, 94, 54], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 85, 35, 37, 56, 90, 6], ⟨467, true, (15791/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [77, 86, 36, 38, 62, 54, 53], ⟨469, true, (17869/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [78, 87, 37, 39, 44, 13, 86], ⟨679, true, (105361/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (105361/1000000)⟩, ⟨469, true, (17869/50000)⟩, ⟨467, true, (15791/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128539/1000000)⟩, ⟨78, false, (611603/1000000)⟩, ⟨689, false, (420641/1000000)⟩, ⟨56, false, (21349/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 23, 97, 43, 17, 19], ⟨456, false, (400789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 24, 98, 44, 19], ⟨156, false, (612347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 17, 71, 12, 111, 64, 110], ⟨27, true, (229159/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 18, 96, 98, 64, 68, 31], ⟨78, true, (391937/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 71, 94, 19, 56, 62, 7], ⟨378, true, (4711/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 92, 94, 13, 68, 63, 62], ⟨137, true, (376313/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 93, 95, 14, 49, 9, 102], ⟨367, true, (105791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [81, 94, 96, 15, 30, 95, 23], ⟨167, true, (153389/1000000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (153389/1000000)⟩, ⟨367, true, (105791/1000000)⟩, ⟨137, true, (376313/1000000)⟩, ⟨378, true, (4711/31250)⟩, ⟨78, true, (391937/1000000)⟩, ⟨27, true, (229159/1000000)⟩, ⟨156, false, (612347/1000000)⟩, ⟨456, false, (400789/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨167, true, (153389/1000000)⟩, ⟨367, true, (105791/1000000)⟩, ⟨137, true, (376313/1000000)⟩, ⟨378, true, (4711/31250)⟩, ⟨78, true, (391937/1000000)⟩, ⟨27, true, (229159/1000000)⟩, ⟨456, false, (400789/1000000)⟩, ⟨679, true, (105361/1000000)⟩, ⟨469, true, (17869/50000)⟩, ⟨467, true, (15791/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128539/1000000)⟩, ⟨78, false, (611603/1000000)⟩, ⟨689, false, (420641/1000000)⟩, ⟨56, false, (21349/40000)⟩, ⟨578, true, (42973/250000)⟩, ⟨478, true, (73053/500000)⟩, ⟨357, true, (37833/250000)⟩, ⟨678, true, (70459/500000)⟩, ⟨468, true, (153161/1000000)⟩, ⟨568, true, (24977/100000)⟩, ⟨179, true, (123987/1000000)⟩, ⟨157, true, (96969/1000000)⟩, ⟨169, true, (10063/50000)⟩, ⟨345, false, (73671/250000)⟩, ⟨135, false, (174277/200000)⟩, ⟨134, false, (89649/125000)⟩, ⟨59, true, (5549/40000)⟩, ⟨245, true, (168677/500000)⟩, ⟨89, true, (510463/1000000)⟩, ⟨18, true, (320247/1000000)⟩, ⟨568, false, (458583/1000000)⟩, ⟨56, true, (20307/62500)⟩, ⟨45, true, (326019/1000000)⟩, ⟨379, true, (133241/1000000)⟩, ⟨234, true, (72133/500000)⟩, ⟨268, true, (120909/1000000)⟩, ⟨356, true, (83019/500000)⟩, ⟨345, true, (25723/200000)⟩, ⟨358, true, (72487/500000)⟩, ⟨489, true, (331419/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 34, 35, 36, 37, 38, 39, 43, 45, 46, 51, 59, 60, 63, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 103, [40, 45], ⟨148, true, (230069/1000000)⟩⟩, ⟨.polynomial 54, [2, 58], ⟨35, true, (705641/1000000)⟩⟩, ⟨.polynomial 55, [59, 20], ⟨58, true, (23149/31250)⟩⟩, ⟨.polynomial 56, [69, 10], ⟨249, true, (705211/1000000)⟩⟩, ⟨.polynomial 57, [5, 61], ⟨135, true, (705641/1000000)⟩⟩, ⟨.polynomial 0, [10, 78, 72], ⟨25, true, (415159/1000000)⟩⟩, ⟨.polynomial 58, [80, 77, 25], ⟨48, true, (339161/1000000)⟩⟩, ⟨.polynomial 62, [18, 75, 44], ⟨235, true, (387577/1000000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (387577/1000000)⟩, ⟨48, true, (339161/1000000)⟩, ⟨25, true, (415159/1000000)⟩, ⟨135, true, (705641/1000000)⟩, ⟨249, true, (705211/1000000)⟩, ⟨58, true, (23149/31250)⟩, ⟨35, true, (705641/1000000)⟩, ⟨148, true, (230069/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [19, 74, 9], ⟨237, true, (32733/100000)⟩⟩, ⟨.polynomial 64, [78, 75, 18], ⟨247, true, (39041/125000)⟩⟩, ⟨.polynomial 105, [76, 46, 28], ⟨278, true, (354827/1000000)⟩⟩, ⟨.polynomial 66, [28, 45, 67], ⟨359, true, (377573/1000000)⟩⟩, ⟨.polynomial 67, [76, 22, 67], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 68, [77, 76, 36], ⟨139, true, (19363/50000)⟩⟩, ⟨.polynomial 69, [74, 73, 35], ⟨149, true, (309987/1000000)⟩⟩, ⟨.polynomial 70, [31, 74, 69], ⟨489, true, (166053/500000)⟩⟩]
def state54 : List Endpoint := [⟨489, true, (166053/500000)⟩, ⟨149, true, (309987/1000000)⟩, ⟨139, true, (19363/50000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (377573/1000000)⟩, ⟨278, true, (354827/1000000)⟩, ⟨247, true, (39041/125000)⟩, ⟨237, true, (32733/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 71, [38, 73, 16], ⟨156, true, (171679/500000)⟩⟩, ⟨.polynomial 72, [74, 73, 24], ⟨569, true, (291361/1000000)⟩⟩, ⟨.polynomial 89, [33, 74, 72], ⟨589, true, (89473/250000)⟩⟩, ⟨.polynomial 5, [16, 91, 46, 49, 69], ⟨15, true, (25857/200000)⟩⟩, ⟨.polynomial 8, [96, 59, 18, 90, 69], ⟨38, true, (105057/1000000)⟩⟩, ⟨.polynomial 9, [59, 8, 86, 16, 47], ⟨358, true, (72747/500000)⟩⟩, ⟨.polynomial 90, [57, 83, 50, 87, 46], ⟨248, true, (30399/200000)⟩⟩, ⟨.polynomial 92, [21, 84, 56, 1, 74], ⟨345, true, (128989/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (128989/1000000)⟩, ⟨248, true, (30399/200000)⟩, ⟨358, true, (72747/500000)⟩, ⟨38, true, (105057/1000000)⟩, ⟨15, true, (25857/200000)⟩, ⟨589, true, (89473/250000)⟩, ⟨569, true, (291361/1000000)⟩, ⟨156, true, (171679/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 73, [4, 41, 97, 19, 77], ⟨157, true, (97193/1000000)⟩⟩, ⟨.polynomial 93, [23, 82, 98, 62, 39], ⟨357, true, (151887/1000000)⟩⟩, ⟨.polynomial 94, [99, 46, 23, 83, 40], ⟨578, true, (86299/500000)⟩⟩, ⟨.polynomial 106, [59, 37, 98, 64, 58], ⟨36, true, (23041/200000)⟩⟩, ⟨.polynomial 75, [60, 83, 99, 11, 59], ⟨16, true, (33881/250000)⟩⟩, ⟨.polynomial 95, [98, 11, 97, 37, 35], ⟨269, true, (30107/200000)⟩⟩, ⟨.polynomial 17, [20, 84, 19, 89, 74], ⟨279, true, (41037/250000)⟩⟩, ⟨.polynomial 76, [89, 3, 17, 63, 19, 2, 56], ⟨69, true, (43083/200000)⟩⟩]
def state56 : List Endpoint := [⟨69, true, (43083/200000)⟩, ⟨279, true, (41037/250000)⟩, ⟨269, true, (30107/200000)⟩, ⟨16, true, (33881/250000)⟩, ⟨36, true, (23041/200000)⟩, ⟨578, true, (86299/500000)⟩, ⟨357, true, (151887/1000000)⟩, ⟨157, true, (97193/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 77, [89, 11, 33, 29, 6, 103, 44], ⟨356, true, (167203/1000000)⟩⟩, ⟨.polynomial 24, [10, 96, 17, 44, 29, 43, 79], ⟨346, true, (157419/1000000)⟩⟩, ⟨.polynomial 26, [14, 50, 64, 96, 31, 94, 77], ⟨47, true, (28097/200000)⟩⟩, ⟨.polynomial 80, [111, 18, 27, 6, 29, 99, 88], ⟨126, true, (140409/1000000)⟩⟩, ⟨.polynomial 29, [69, 91, 97, 7, 29, 19, 87], ⟨146, true, (90917/500000)⟩⟩, ⟨.polynomial 97, [113, 57, 29, 108, 31, 47, 90], ⟨268, true, (30533/250000)⟩⟩, ⟨.polynomial 98, [103, 8, 15, 101, 108, 46, 51], ⟨234, true, (1459/10000)⟩⟩, ⟨.polynomial 99, [38, 102, 26, 47, 104, 62, 65], ⟨689, true, (205959/1000000)⟩⟩]
def state57 : List Endpoint := [⟨689, true, (205959/1000000)⟩, ⟨234, true, (1459/10000)⟩, ⟨268, true, (30533/250000)⟩, ⟨146, true, (90917/500000)⟩, ⟨126, true, (140409/1000000)⟩, ⟨47, true, (28097/200000)⟩, ⟨346, true, (157419/1000000)⟩, ⟨356, true, (167203/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨689, true, (205959/1000000)⟩, ⟨234, true, (1459/10000)⟩, ⟨268, true, (30533/250000)⟩, ⟨146, true, (90917/500000)⟩, ⟨126, true, (140409/1000000)⟩, ⟨47, true, (28097/200000)⟩, ⟨346, true, (157419/1000000)⟩, ⟨356, true, (167203/1000000)⟩, ⟨69, true, (43083/200000)⟩, ⟨279, true, (41037/250000)⟩, ⟨16, true, (33881/250000)⟩, ⟨36, true, (23041/200000)⟩, ⟨578, true, (86299/500000)⟩, ⟨357, true, (151887/1000000)⟩, ⟨157, true, (97193/1000000)⟩, ⟨345, true, (128989/1000000)⟩, ⟨358, true, (72747/500000)⟩, ⟨38, true, (105057/1000000)⟩, ⟨15, true, (25857/200000)⟩, ⟨589, true, (89473/250000)⟩, ⟨569, true, (291361/1000000)⟩, ⟨489, true, (166053/500000)⟩, ⟨149, true, (309987/1000000)⟩, ⟨139, true, (19363/50000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨247, true, (39041/125000)⟩, ⟨237, true, (32733/100000)⟩, ⟨48, true, (339161/1000000)⟩, ⟨25, true, (415159/1000000)⟩, ⟨135, true, (705641/1000000)⟩, ⟨249, true, (705211/1000000)⟩, ⟨58, true, (23149/31250)⟩, ⟨35, true, (705641/1000000)⟩, ⟨167, true, (153389/1000000)⟩, ⟨367, true, (105791/1000000)⟩, ⟨137, true, (376313/1000000)⟩, ⟨378, true, (4711/31250)⟩, ⟨78, true, (391937/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (21349/40000)⟩, ⟨179, true, (123987/1000000)⟩, ⟨245, true, (168677/500000)⟩, ⟨89, true, (510463/1000000)⟩, ⟨56, true, (20307/62500)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 50, 54, 61, 68, 69, 72, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 32, [29, 56, 24, 58, 16, 40, 46], ⟨379, true, (26687/200000)⟩⟩, ⟨.polynomial 33, [44, 57, 60, 43, 76, 1, 46], ⟨67, true, (140047/1000000)⟩⟩, ⟨.polynomial 100, [43, 2, 72, 23, 73, 21, 51], ⟨456, true, (152483/1000000)⟩⟩, ⟨.polynomial 82, [14, 1, 37], ⟨37, true, (361043/1000000)⟩⟩, ⟨.polynomial 35, [9, 79, 68], ⟨45, true, (65297/200000)⟩⟩, ⟨.polynomial 36, [80, 3, 64], ⟨56, true, (326047/1000000)⟩⟩, ⟨.polynomial 83, [0, 59, 79], ⟨568, false, (57181/125000)⟩⟩, ⟨.polynomial 38, [17, 80, 64], ⟨18, true, (80381/250000)⟩⟩]
def state58 : List Endpoint := [⟨18, true, (80381/250000)⟩, ⟨568, false, (57181/125000)⟩, ⟨56, true, (326047/1000000)⟩, ⟨45, true, (65297/200000)⟩, ⟨37, true, (361043/1000000)⟩, ⟨456, true, (152483/1000000)⟩, ⟨67, true, (140047/1000000)⟩, ⟨379, true, (26687/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 101, [81, 16, 8], ⟨89, true, (257187/500000)⟩⟩, ⟨.polynomial 102, [80, 79, 6], ⟨245, true, (338483/1000000)⟩⟩, ⟨.polynomial 104, [16, 76, 13], ⟨134, true, (432253/1000000)⟩⟩, ⟨.polynomial 85, [75, 73, 25], ⟨145, true, (283193/1000000)⟩⟩, ⟨.polynomial 47, [26, 71, 45], ⟨156, true, (171791/500000)⟩⟩, ⟨.polynomial 48, [25, 71, 69], ⟨589, true, (179299/500000)⟩⟩, ⟨.polynomial 49, [34, 53], ⟨59, true, (2787/20000)⟩⟩, ⟨.polynomial 52, [3], ⟨134, false, (716807/1000000)⟩⟩]
def state59 : List Endpoint := [⟨134, false, (716807/1000000)⟩, ⟨59, true, (2787/20000)⟩, ⟨589, true, (179299/500000)⟩, ⟨156, true, (171791/500000)⟩, ⟨145, true, (283193/1000000)⟩, ⟨134, true, (432253/1000000)⟩, ⟨245, true, (338483/1000000)⟩, ⟨89, true, (257187/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [5], ⟨145, false, (567747/1000000)⟩⟩, ⟨.polynomial 53, [32], ⟨135, false, (871011/1000000)⟩⟩, ⟨.polynomial 53, [47], ⟨345, false, (294359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 26, 13, 30, 93, 42, 79], ⟨169, true, (202461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [75, 33, 95, 16, 38, 49], ⟨157, true, (3891/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 34, 96, 17, 95, 44, 81], ⟨179, true, (62111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [66, 56, 20, 33, 53, 38, 34], ⟨568, true, (62699/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 88, 31, 34, 50, 90, 44], ⟨468, true, (153719/1000000)⟩⟩]
def state60 : List Endpoint := [⟨468, true, (153719/1000000)⟩, ⟨568, true, (62699/250000)⟩, ⟨179, true, (62111/500000)⟩, ⟨157, true, (3891/40000)⟩, ⟨169, true, (202461/1000000)⟩, ⟨345, false, (294359/1000000)⟩, ⟨135, false, (871011/1000000)⟩, ⟨145, false, (567747/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [78, 89, 32, 35, 61, 60, 80], ⟨678, true, (141443/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [64, 84, 23, 100, 57, 32], ⟨357, true, (15209/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 85, 24, 101, 53, 89, 2], ⟨478, true, (18309/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 86, 25, 102, 58, 4], ⟨578, true, (172777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [81, 5, 101, 22, 81], ⟨56, false, (532699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [82, 6, 102, 23, 81, 15], ⟨689, false, (419399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [83, 2, 67, 105, 83], ⟨78, false, (305359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 104, 29, 109, 57, 103], ⟨236, true, (128683/1000000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (128683/1000000)⟩, ⟨78, false, (305359/500000)⟩, ⟨689, false, (419399/1000000)⟩, ⟨56, false, (532699/1000000)⟩, ⟨578, true, (172777/1000000)⟩, ⟨478, true, (18309/125000)⟩, ⟨357, true, (15209/100000)⟩, ⟨678, true, (141443/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [82, 89, 34, 36, 57, 94, 5], ⟨467, true, (25309/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 90, 35, 37, 63, 55, 54], ⟨469, true, (71581/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [84, 91, 36, 38, 43, 12, 90], ⟨679, true, (52769/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 22, 101, 42, 16, 18], ⟨456, false, (199643/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 23, 102, 43, 18], ⟨156, false, (76351/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 16, 72, 11, 115, 65, 114], ⟨27, true, (116093/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 17, 100, 102, 65, 69, 30], ⟨78, true, (19661/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 72, 98, 18, 55, 63, 77], ⟨378, true, (30207/200000)⟩⟩]
def state62 : List Endpoint := [⟨378, true, (30207/200000)⟩, ⟨78, true, (19661/50000)⟩, ⟨27, true, (116093/500000)⟩, ⟨156, false, (76351/125000)⟩, ⟨456, false, (199643/500000)⟩, ⟨679, true, (52769/500000)⟩, ⟨469, true, (71581/200000)⟩, ⟨467, true, (25309/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨378, true, (30207/200000)⟩, ⟨78, true, (19661/50000)⟩, ⟨27, true, (116093/500000)⟩, ⟨456, false, (199643/500000)⟩, ⟨679, true, (52769/500000)⟩, ⟨469, true, (71581/200000)⟩, ⟨467, true, (25309/200000)⟩, ⟨236, true, (128683/1000000)⟩, ⟨78, false, (305359/500000)⟩, ⟨689, false, (419399/1000000)⟩, ⟨56, false, (532699/1000000)⟩, ⟨578, true, (172777/1000000)⟩, ⟨478, true, (18309/125000)⟩, ⟨357, true, (15209/100000)⟩, ⟨678, true, (141443/1000000)⟩, ⟨468, true, (153719/1000000)⟩, ⟨568, true, (62699/250000)⟩, ⟨179, true, (62111/500000)⟩, ⟨157, true, (3891/40000)⟩, ⟨169, true, (202461/1000000)⟩, ⟨345, false, (294359/1000000)⟩, ⟨135, false, (871011/1000000)⟩, ⟨134, false, (716807/1000000)⟩, ⟨59, true, (2787/20000)⟩, ⟨156, true, (171791/500000)⟩, ⟨245, true, (338483/1000000)⟩, ⟨89, true, (257187/500000)⟩, ⟨18, true, (80381/250000)⟩, ⟨568, false, (57181/125000)⟩, ⟨56, true, (326047/1000000)⟩, ⟨45, true, (65297/200000)⟩, ⟨379, true, (26687/200000)⟩, ⟨234, true, (1459/10000)⟩, ⟨268, true, (30533/250000)⟩, ⟨356, true, (167203/1000000)⟩, ⟨345, true, (128989/1000000)⟩, ⟨38, true, (105057/1000000)⟩, ⟨489, true, (166053/500000)⟩, ⟨139, true, (19363/50000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨135, true, (705641/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 30, 31, 32, 33, 34, 35, 39, 41, 42, 47, 55, 57, 61, 63, 64, 69, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 54, 56, 11, 40, 39, 38], ⟨137, true, (377019/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 55, 57, 12, 35, 42, 64], ⟨367, true, (26487/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 56, 58, 13, 26, 57, 21], ⟨167, true, (154049/1000000)⟩⟩, ⟨.polynomial 103, [40, 49], ⟨148, true, (115273/500000)⟩⟩, ⟨.polynomial 54, [2, 61], ⟨35, true, (352899/500000)⟩⟩, ⟨.polynomial 55, [62, 19], ⟨58, true, (741293/1000000)⟩⟩, ⟨.polynomial 56, [72, 10], ⟨249, true, (176347/250000)⟩⟩, ⟨.polynomial 57, [5, 64], ⟨135, true, (352899/500000)⟩⟩]
def state63 : List Endpoint := [⟨135, true, (352899/500000)⟩, ⟨249, true, (176347/250000)⟩, ⟨58, true, (741293/1000000)⟩, ⟨35, true, (352899/500000)⟩, ⟨148, true, (115273/500000)⟩, ⟨167, true, (154049/1000000)⟩, ⟨367, true, (26487/250000)⟩, ⟨137, true, (377019/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [10, 81, 75], ⟨25, true, (209093/500000)⟩⟩, ⟨.polynomial 58, [83, 80, 24], ⟨48, true, (339719/1000000)⟩⟩, ⟨.polynomial 62, [17, 78, 44], ⟨235, true, (194443/500000)⟩⟩, ⟨.polynomial 63, [18, 77, 9], ⟨237, true, (327631/1000000)⟩⟩, ⟨.polynomial 64, [81, 78, 18], ⟨247, true, (62509/200000)⟩⟩, ⟨.polynomial 105, [79, 46, 27], ⟨278, true, (14263/40000)⟩⟩, ⟨.polynomial 66, [27, 45, 70], ⟨359, true, (15141/40000)⟩⟩, ⟨.polynomial 68, [79, 78, 34], ⟨139, true, (388461/1000000)⟩⟩]
def state64 : List Endpoint := [⟨139, true, (388461/1000000)⟩, ⟨359, true, (15141/40000)⟩, ⟨278, true, (14263/40000)⟩, ⟨247, true, (62509/200000)⟩, ⟨237, true, (327631/1000000)⟩, ⟨235, true, (194443/500000)⟩, ⟨48, true, (339719/1000000)⟩, ⟨25, true, (209093/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [76, 75, 33], ⟨149, true, (155111/500000)⟩⟩, ⟨.polynomial 70, [29, 76, 71], ⟨489, true, (41559/125000)⟩⟩, ⟨.polynomial 71, [36, 75, 15], ⟨156, true, (86081/250000)⟩⟩, ⟨.polynomial 72, [76, 75, 23], ⟨569, true, (145769/500000)⟩⟩, ⟨.polynomial 89, [31, 76, 74], ⟨589, true, (358777/1000000)⟩⟩, ⟨.polynomial 3, [97, 15, 12, 57, 74], ⟨28, true, (64389/500000)⟩⟩, ⟨.polynomial 5, [16, 94, 45, 49, 72], ⟨15, true, (32443/250000)⟩⟩, ⟨.polynomial 9, [58, 62, 88, 15, 45], ⟨358, true, (583/4000)⟩⟩]
def state65 : List Endpoint := [⟨358, true, (583/4000)⟩, ⟨15, true, (32443/250000)⟩, ⟨28, true, (64389/500000)⟩, ⟨589, true, (358777/1000000)⟩, ⟨569, true, (145769/500000)⟩, ⟨156, true, (86081/250000)⟩, ⟨489, true, (41559/125000)⟩, ⟨149, true, (155111/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 90, [56, 85, 49, 89, 44], ⟨248, true, (38259/250000)⟩⟩, ⟨.polynomial 92, [20, 86, 55, 1, 76], ⟨345, true, (64589/500000)⟩⟩, ⟨.polynomial 73, [3, 39, 99, 18, 79], ⟨157, true, (48703/500000)⟩⟩, ⟨.polynomial 93, [22, 84, 100, 61, 37], ⟨357, true, (15241/100000)⟩⟩, ⟨.polynomial 94, [101, 44, 22, 85, 38], ⟨578, true, (173201/1000000)⟩⟩, ⟨.polynomial 106, [58, 70, 100, 63, 57], ⟨36, true, (58007/500000)⟩⟩, ⟨.polynomial 75, [59, 85, 101, 11, 58], ⟨16, true, (136287/1000000)⟩⟩, ⟨.polynomial 95, [100, 11, 99, 36, 34], ⟨269, true, (30253/200000)⟩⟩]
def state66 : List Endpoint := [⟨269, true, (30253/200000)⟩, ⟨16, true, (136287/1000000)⟩, ⟨36, true, (58007/500000)⟩, ⟨578, true, (173201/1000000)⟩, ⟨357, true, (15241/100000)⟩, ⟨157, true, (48703/500000)⟩, ⟨345, true, (64589/500000)⟩, ⟨248, true, (38259/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 17, [19, 86, 18, 91, 77], ⟨279, true, (164631/1000000)⟩⟩, ⟨.polynomial 107, [11, 9, 27, 103, 82], ⟨38, true, (105143/1000000)⟩⟩, ⟨.polynomial 76, [92, 4, 18, 63, 19, 3, 55], ⟨69, true, (54257/250000)⟩⟩, ⟨.polynomial 77, [92, 1, 33, 29, 7, 106, 43], ⟨356, true, (8391/50000)⟩⟩, ⟨.polynomial 24, [11, 99, 18, 43, 29, 77, 83], ⟨346, true, (157661/1000000)⟩⟩, ⟨.polynomial 26, [14, 49, 64, 99, 31, 97, 81], ⟨47, true, (140827/1000000)⟩⟩, ⟨.polynomial 80, [114, 19, 27, 7, 29, 102, 91], ⟨126, true, (70687/500000)⟩⟩, ⟨.polynomial 29, [69, 94, 100, 8, 29, 20, 90], ⟨146, true, (91279/500000)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (91279/500000)⟩, ⟨126, true, (70687/500000)⟩, ⟨47, true, (140827/1000000)⟩, ⟨346, true, (157661/1000000)⟩, ⟨356, true, (8391/50000)⟩, ⟨69, true, (54257/250000)⟩, ⟨38, true, (105143/1000000)⟩, ⟨279, true, (164631/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨146, true, (91279/500000)⟩, ⟨126, true, (70687/500000)⟩, ⟨47, true, (140827/1000000)⟩, ⟨346, true, (157661/1000000)⟩, ⟨356, true, (8391/50000)⟩, ⟨69, true, (54257/250000)⟩, ⟨38, true, (105143/1000000)⟩, ⟨279, true, (164631/1000000)⟩, ⟨269, true, (30253/200000)⟩, ⟨16, true, (136287/1000000)⟩, ⟨36, true, (58007/500000)⟩, ⟨578, true, (173201/1000000)⟩, ⟨357, true, (15241/100000)⟩, ⟨157, true, (48703/500000)⟩, ⟨345, true, (64589/500000)⟩, ⟨248, true, (38259/250000)⟩, ⟨358, true, (583/4000)⟩, ⟨15, true, (32443/250000)⟩, ⟨589, true, (358777/1000000)⟩, ⟨569, true, (145769/500000)⟩, ⟨489, true, (41559/125000)⟩, ⟨149, true, (155111/500000)⟩, ⟨139, true, (388461/1000000)⟩, ⟨247, true, (62509/200000)⟩, ⟨237, true, (327631/1000000)⟩, ⟨235, true, (194443/500000)⟩, ⟨48, true, (339719/1000000)⟩, ⟨25, true, (209093/500000)⟩, ⟨135, true, (352899/500000)⟩, ⟨249, true, (176347/250000)⟩, ⟨58, true, (741293/1000000)⟩, ⟨35, true, (352899/500000)⟩, ⟨148, true, (115273/500000)⟩, ⟨167, true, (154049/1000000)⟩, ⟨367, true, (26487/250000)⟩, ⟨137, true, (377019/1000000)⟩, ⟨378, true, (30207/200000)⟩, ⟨78, true, (19661/50000)⟩, ⟨469, true, (71581/200000)⟩, ⟨689, false, (419399/1000000)⟩, ⟨56, false, (532699/1000000)⟩, ⟨568, true, (62699/250000)⟩, ⟨179, true, (62111/500000)⟩, ⟨169, true, (202461/1000000)⟩, ⟨134, false, (716807/1000000)⟩, ⟨245, true, (338483/1000000)⟩, ⟨89, true, (257187/500000)⟩, ⟨56, true, (326047/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 49, 50, 56, 57, 59, 62, 65, 66, 69, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 97, [84, 41, 25, 79, 27, 49, 61], ⟨268, true, (122777/1000000)⟩⟩, ⟨.polynomial 98, [74, 9, 16, 72, 79, 39, 40], ⟨234, true, (146841/1000000)⟩⟩, ⟨.polynomial 99, [34, 73, 50, 40, 75, 45, 46], ⟨689, true, (51627/250000)⟩⟩, ⟨.polynomial 32, [31, 65, 51, 67, 19, 45, 55], ⟨379, true, (133531/1000000)⟩⟩, ⟨.polynomial 33, [51, 66, 69, 50, 85, 1, 55], ⟨67, true, (140799/1000000)⟩⟩, ⟨.polynomial 100, [50, 2, 81, 25, 82, 23, 60], ⟨456, true, (153093/1000000)⟩⟩, ⟨.polynomial 82, [16, 1, 40], ⟨37, true, (362761/1000000)⟩⟩, ⟨.polynomial 35, [9, 88, 77], ⟨45, true, (326827/1000000)⟩⟩]
def state68 : List Endpoint := [⟨45, true, (326827/1000000)⟩, ⟨37, true, (362761/1000000)⟩, ⟨456, true, (153093/1000000)⟩, ⟨67, true, (140799/1000000)⟩, ⟨379, true, (133531/1000000)⟩, ⟨689, true, (51627/250000)⟩, ⟨234, true, (146841/1000000)⟩, ⟨268, true, (122777/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [89, 3, 73], ⟨56, true, (326799/1000000)⟩⟩, ⟨.polynomial 83, [0, 68, 88], ⟨568, false, (57087/125000)⟩⟩, ⟨.polynomial 38, [19, 89, 73], ⟨18, true, (322287/1000000)⟩⟩, ⟨.polynomial 101, [90, 16, 8], ⟨89, true, (64567/125000)⟩⟩, ⟨.polynomial 102, [89, 88, 6], ⟨245, true, (339093/1000000)⟩⟩, ⟨.polynomial 104, [16, 85, 13], ⟨134, true, (433219/1000000)⟩⟩, ⟨.polynomial 85, [84, 82, 27], ⟨145, true, (141703/500000)⟩⟩, ⟨.polynomial 47, [28, 80, 48], ⟨156, true, (68891/200000)⟩⟩]
def state69 : List Endpoint := [⟨156, true, (68891/200000)⟩, ⟨145, true, (141703/500000)⟩, ⟨134, true, (433219/1000000)⟩, ⟨245, true, (339093/1000000)⟩, ⟨89, true, (64567/125000)⟩, ⟨18, true, (322287/1000000)⟩, ⟨568, false, (57087/125000)⟩, ⟨56, true, (326799/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 49, [35, 56], ⟨59, true, (139727/1000000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (358297/500000)⟩⟩, ⟨.polynomial 52, [4], ⟨145, false, (566781/1000000)⟩⟩, ⟨.polynomial 53, [33], ⟨135, false, (435411/500000)⟩⟩, ⟨.polynomial 53, [48], ⟨345, false, (147101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 25, 12, 31, 101, 43, 87], ⟨169, true, (101581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 34, 103, 15, 39, 50], ⟨157, true, (97453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 35, 104, 16, 103, 45, 89], ⟨179, true, (124349/1000000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (124349/1000000)⟩, ⟨157, true, (97453/1000000)⟩, ⟨169, true, (101581/500000)⟩, ⟨345, false, (147101/500000)⟩, ⟨135, false, (435411/500000)⟩, ⟨145, false, (566781/1000000)⟩, ⟨134, false, (358297/500000)⟩, ⟨59, true, (139727/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [74, 58, 19, 34, 54, 40, 35], ⟨568, true, (125673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 96, 30, 35, 51, 98, 45], ⟨468, true, (30813/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 97, 31, 36, 63, 62, 88], ⟨678, true, (141773/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [67, 92, 22, 108, 58, 31], ⟨357, true, (76259/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 93, 23, 109, 54, 97, 2], ⟨478, true, (146733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [69, 94, 24, 110, 59, 4], ⟨578, true, (173297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [89, 5, 109, 21, 89], ⟨56, false, (532149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [90, 1, 68, 112, 90], ⟨78, false, (305099/500000)⟩⟩]
def state71 : List Endpoint := [⟨78, false, (305099/500000)⟩, ⟨56, false, (532149/1000000)⟩, ⟨578, true, (173297/1000000)⟩, ⟨478, true, (146733/1000000)⟩, ⟨357, true, (76259/500000)⟩, ⟨678, true, (141773/1000000)⟩, ⟨468, true, (30813/200000)⟩, ⟨568, true, (125673/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨78, false, (305099/500000)⟩, ⟨56, false, (532149/1000000)⟩, ⟨578, true, (173297/1000000)⟩, ⟨478, true, (146733/1000000)⟩, ⟨357, true, (76259/500000)⟩, ⟨678, true, (141773/1000000)⟩, ⟨468, true, (30813/200000)⟩, ⟨568, true, (125673/500000)⟩, ⟨179, true, (124349/1000000)⟩, ⟨157, true, (97453/1000000)⟩, ⟨169, true, (101581/500000)⟩, ⟨345, false, (147101/500000)⟩, ⟨135, false, (435411/500000)⟩, ⟨145, false, (566781/1000000)⟩, ⟨134, false, (358297/500000)⟩, ⟨59, true, (139727/1000000)⟩, ⟨156, true, (68891/200000)⟩, ⟨245, true, (339093/1000000)⟩, ⟨89, true, (64567/125000)⟩, ⟨18, true, (322287/1000000)⟩, ⟨568, false, (57087/125000)⟩, ⟨56, true, (326799/1000000)⟩, ⟨45, true, (326827/1000000)⟩, ⟨67, true, (140799/1000000)⟩, ⟨379, true, (133531/1000000)⟩, ⟨234, true, (146841/1000000)⟩, ⟨268, true, (122777/1000000)⟩, ⟨126, true, (70687/500000)⟩, ⟨356, true, (8391/50000)⟩, ⟨38, true, (105143/1000000)⟩, ⟨279, true, (164631/1000000)⟩, ⟨345, true, (64589/500000)⟩, ⟨358, true, (583/4000)⟩, ⟨489, true, (41559/125000)⟩, ⟨149, true, (155111/500000)⟩, ⟨139, true, (388461/1000000)⟩, ⟨247, true, (62509/200000)⟩, ⟨237, true, (327631/1000000)⟩, ⟨48, true, (339719/1000000)⟩, ⟨25, true, (209093/500000)⟩, ⟨135, true, (352899/500000)⟩, ⟨249, true, (176347/250000)⟩, ⟨58, true, (741293/1000000)⟩, ⟨167, true, (154049/1000000)⟩, ⟨137, true, (377019/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 33, 36, 38, 39, 46, 48, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 65, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 76, 23, 81, 37, 75], ⟨236, true, (3219/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [54, 61, 27, 28, 37, 66, 4], ⟨467, true, (31669/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [55, 62, 28, 29, 43, 36, 35], ⟨469, true, (358181/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [56, 63, 29, 30, 33, 11, 62], ⟨679, true, (21127/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 20, 73, 32, 16], ⟨156, false, (305001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 14, 49, 9, 86, 44, 85], ⟨27, true, (58447/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 15, 71, 73, 44, 48, 25], ⟨78, true, (98509/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 50, 69, 16, 39, 52, 53], ⟨378, true, (7559/50000)⟩⟩]
def state72 : List Endpoint := [⟨378, true, (7559/50000)⟩, ⟨78, true, (98509/250000)⟩, ⟨27, true, (58447/250000)⟩, ⟨156, false, (305001/500000)⟩, ⟨679, true, (21127/200000)⟩, ⟨469, true, (358181/1000000)⟩, ⟨467, true, (31669/250000)⟩, ⟨236, true, (3219/25000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 67, 69, 10, 48, 53, 43], ⟨137, true, (188703/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 68, 70, 11, 37, 55, 77], ⟨367, true, (106031/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 69, 71, 12, 26, 70, 20], ⟨167, true, (6177/40000)⟩⟩, ⟨.polynomial 103, [44, 62], ⟨148, true, (577/2500)⟩⟩, ⟨.polynomial 54, [2, 74], ⟨35, true, (705881/1000000)⟩⟩, ⟨.polynomial 55, [75, 18], ⟨58, true, (741623/1000000)⟩⟩, ⟨.polynomial 56, [85, 10], ⟨249, true, (141097/200000)⟩⟩, ⟨.polynomial 57, [5, 77], ⟨135, true, (705881/1000000)⟩⟩]
def state73 : List Endpoint := [⟨135, true, (705881/1000000)⟩, ⟨249, true, (141097/200000)⟩, ⟨58, true, (741623/1000000)⟩, ⟨35, true, (705881/1000000)⟩, ⟨148, true, (577/2500)⟩, ⟨167, true, (6177/40000)⟩, ⟨367, true, (106031/1000000)⟩, ⟨137, true, (188703/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 0, [10, 94, 88], ⟨25, true, (104947/250000)⟩⟩, ⟨.polynomial 58, [96, 93, 23], ⟨48, true, (68013/200000)⟩⟩, ⟨.polynomial 62, [17, 91, 46], ⟨235, true, (19479/50000)⟩⟩, ⟨.polynomial 63, [18, 90, 9], ⟨237, true, (327791/1000000)⟩⟩, ⟨.polynomial 64, [94, 91, 18], ⟨247, true, (78169/250000)⟩⟩, ⟨.polynomial 105, [92, 47, 26], ⟨278, true, (7151/20000)⟩⟩, ⟨.polynomial 66, [26, 46, 83], ⟨359, true, (379049/1000000)⟩⟩, ⟨.polynomial 68, [92, 91, 33], ⟨139, true, (194581/500000)⟩⟩]
def state74 : List Endpoint := [⟨139, true, (194581/500000)⟩, ⟨359, true, (379049/1000000)⟩, ⟨278, true, (7151/20000)⟩, ⟨247, true, (78169/250000)⟩, ⟨237, true, (327791/1000000)⟩, ⟨235, true, (19479/50000)⟩, ⟨48, true, (68013/200000)⟩, ⟨25, true, (104947/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [89, 88, 32], ⟨149, true, (310349/1000000)⟩⟩, ⟨.polynomial 70, [28, 89, 84], ⟨489, true, (332733/1000000)⟩⟩, ⟨.polynomial 71, [35, 88, 15], ⟨156, true, (172439/500000)⟩⟩, ⟨.polynomial 72, [89, 88, 23], ⟨569, true, (58327/200000)⟩⟩, ⟨.polynomial 3, [109, 14, 11, 57, 86], ⟨28, true, (64523/500000)⟩⟩, ⟨.polynomial 5, [15, 106, 44, 48, 84], ⟨15, true, (130067/1000000)⟩⟩, ⟨.polynomial 9, [61, 75, 100, 14, 44], ⟨358, true, (145883/1000000)⟩⟩, ⟨.polynomial 90, [56, 97, 48, 101, 42], ⟨248, true, (19201/125000)⟩⟩]
def state75 : List Endpoint := [⟨248, true, (19201/125000)⟩, ⟨358, true, (145883/1000000)⟩, ⟨15, true, (130067/1000000)⟩, ⟨28, true, (64523/500000)⟩, ⟨569, true, (58327/200000)⟩, ⟨156, true, (172439/500000)⟩, ⟨489, true, (332733/1000000)⟩, ⟨149, true, (310349/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨248, true, (19201/125000)⟩, ⟨358, true, (145883/1000000)⟩, ⟨15, true, (130067/1000000)⟩, ⟨28, true, (64523/500000)⟩, ⟨569, true, (58327/200000)⟩, ⟨156, true, (172439/500000)⟩, ⟨489, true, (332733/1000000)⟩, ⟨149, true, (310349/1000000)⟩, ⟨139, true, (194581/500000)⟩, ⟨359, true, (379049/1000000)⟩, ⟨278, true, (7151/20000)⟩, ⟨247, true, (78169/250000)⟩, ⟨237, true, (327791/1000000)⟩, ⟨235, true, (19479/50000)⟩, ⟨48, true, (68013/200000)⟩, ⟨25, true, (104947/250000)⟩, ⟨135, true, (705881/1000000)⟩, ⟨249, true, (141097/200000)⟩, ⟨58, true, (741623/1000000)⟩, ⟨35, true, (705881/1000000)⟩, ⟨148, true, (577/2500)⟩, ⟨167, true, (6177/40000)⟩, ⟨367, true, (106031/1000000)⟩, ⟨137, true, (188703/500000)⟩, ⟨378, true, (7559/50000)⟩, ⟨78, true, (98509/250000)⟩, ⟨469, true, (358181/1000000)⟩, ⟨236, true, (3219/25000)⟩, ⟨78, false, (305099/500000)⟩, ⟨56, false, (532149/1000000)⟩, ⟨478, true, (146733/1000000)⟩, ⟨357, true, (76259/500000)⟩, ⟨568, true, (125673/500000)⟩, ⟨179, true, (124349/1000000)⟩, ⟨169, true, (101581/500000)⟩, ⟨135, false, (435411/500000)⟩, ⟨134, false, (358297/500000)⟩, ⟨89, true, (64567/125000)⟩, ⟨18, true, (322287/1000000)⟩, ⟨568, false, (57087/125000)⟩, ⟨56, true, (326799/1000000)⟩, ⟨45, true, (326827/1000000)⟩, ⟨356, true, (8391/50000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 35, 36, 39, 40, 42, 44, 46, 50, 51, 52, 53, 54, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 92, [19, 64, 41, 1, 54], ⟨345, true, (64647/500000)⟩⟩, ⟨.polynomial 73, [3, 32, 77, 17, 57], ⟨157, true, (9753/100000)⟩⟩, ⟨.polynomial 93, [21, 62, 78, 44, 31], ⟨357, true, (15269/100000)⟩⟩, ⟨.polynomial 94, [79, 35, 21, 63, 32], ⟨578, true, (86767/500000)⟩⟩, ⟨.polynomial 106, [44, 48, 78, 46, 43], ⟨36, true, (2913/25000)⟩⟩, ⟨.polynomial 75, [45, 63, 79, 10, 44], ⟨16, true, (136777/1000000)⟩⟩, ⟨.polynomial 17, [17, 63, 16, 68, 54], ⟨279, true, (164903/1000000)⟩⟩, ⟨.polynomial 107, [10, 8, 25, 80, 59], ⟨38, true, (105247/1000000)⟩⟩]
def state76 : List Endpoint := [⟨38, true, (105247/1000000)⟩, ⟨279, true, (164903/1000000)⟩, ⟨16, true, (136777/1000000)⟩, ⟨36, true, (2913/25000)⟩, ⟨578, true, (86767/500000)⟩, ⟨357, true, (15269/100000)⟩, ⟨157, true, (9753/100000)⟩, ⟨345, true, (64647/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 76, [69, 3, 16, 48, 17, 2, 43], ⟨69, true, (218023/1000000)⟩⟩, ⟨.polynomial 77, [69, 1, 31, 27, 6, 83, 37], ⟨356, true, (8409/50000)⟩⟩, ⟨.polynomial 24, [10, 76, 16, 37, 27, 54, 60], ⟨346, true, (78901/500000)⟩⟩, ⟨.polynomial 26, [13, 41, 49, 76, 29, 74, 58], ⟨47, true, (141041/1000000)⟩⟩, ⟨.polynomial 80, [91, 17, 25, 6, 27, 79, 68], ⟨126, true, (17741/125000)⟩⟩, ⟨.polynomial 29, [54, 71, 77, 7, 27, 18, 67], ⟨146, true, (182997/1000000)⟩⟩, ⟨.polynomial 97, [93, 46, 27, 88, 29, 58, 70], ⟨268, true, (1539/12500)⟩⟩, ⟨.polynomial 99, [35, 81, 58, 41, 83, 49, 51], ⟨689, true, (206809/1000000)⟩⟩]
def state77 : List Endpoint := [⟨689, true, (206809/1000000)⟩, ⟨268, true, (1539/12500)⟩, ⟨146, true, (182997/1000000)⟩, ⟨126, true, (17741/125000)⟩, ⟨47, true, (141041/1000000)⟩, ⟨346, true, (78901/500000)⟩, ⟨356, true, (8409/50000)⟩, ⟨69, true, (218023/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 32, [32, 73, 59, 75, 17, 49, 63], ⟨379, true, (66791/500000)⟩⟩, ⟨.polynomial 33, [57, 74, 77, 54, 93, 1, 63], ⟨67, true, (8827/62500)⟩⟩, ⟨.polynomial 82, [13, 0, 40], ⟨37, true, (363783/1000000)⟩⟩, ⟨.polynomial 35, [7, 95, 84], ⟨45, true, (327041/1000000)⟩⟩, ⟨.polynomial 36, [96, 2, 80], ⟨56, true, (5113/15625)⟩⟩, ⟨.polynomial 83, [0, 75, 95], ⟨568, false, (456263/1000000)⟩⟩, ⟨.polynomial 38, [16, 96, 80], ⟨18, true, (322777/1000000)⟩⟩, ⟨.polynomial 101, [97, 14, 7], ⟨89, true, (64729/125000)⟩⟩]
def state78 : List Endpoint := [⟨89, true, (64729/125000)⟩, ⟨18, true, (322777/1000000)⟩, ⟨568, false, (456263/1000000)⟩, ⟨56, true, (5113/15625)⟩, ⟨45, true, (327041/1000000)⟩, ⟨37, true, (363783/1000000)⟩, ⟨67, true, (8827/62500)⟩, ⟨379, true, (66791/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 104, [13, 91, 10], ⟨134, true, (433799/1000000)⟩⟩, ⟨.polynomial 85, [90, 88, 23], ⟨145, true, (28353/100000)⟩⟩, ⟨.polynomial 47, [24, 86, 47], ⟨156, true, (68991/200000)⟩⟩, ⟨.polynomial 49, [31, 56], ⟨59, true, (13993/100000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (71647/100000)⟩⟩, ⟨.polynomial 52, [4], ⟨145, false, (566201/1000000)⟩⟩, ⟨.polynomial 53, [29], ⟨135, false, (435353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 21, 10, 26, 106, 39, 92], ⟨169, true, (203569/1000000)⟩⟩]
def state79 : List Endpoint := [⟨169, true, (203569/1000000)⟩, ⟨135, false, (435353/500000)⟩, ⟨145, false, (566201/1000000)⟩, ⟨134, false, (71647/100000)⟩, ⟨59, true, (13993/100000)⟩, ⟨156, true, (68991/200000)⟩, ⟨145, true, (28353/100000)⟩, ⟨134, true, (433799/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨169, true, (203569/1000000)⟩, ⟨135, false, (435353/500000)⟩, ⟨145, false, (566201/1000000)⟩, ⟨134, false, (71647/100000)⟩, ⟨59, true, (13993/100000)⟩, ⟨156, true, (68991/200000)⟩, ⟨89, true, (64729/125000)⟩, ⟨18, true, (322777/1000000)⟩, ⟨568, false, (456263/1000000)⟩, ⟨56, true, (5113/15625)⟩, ⟨45, true, (327041/1000000)⟩, ⟨37, true, (363783/1000000)⟩, ⟨67, true, (8827/62500)⟩, ⟨379, true, (66791/500000)⟩, ⟨268, true, (1539/12500)⟩, ⟨126, true, (17741/125000)⟩, ⟨356, true, (8409/50000)⟩, ⟨69, true, (218023/1000000)⟩, ⟨38, true, (105247/1000000)⟩, ⟨279, true, (164903/1000000)⟩, ⟨36, true, (2913/25000)⟩, ⟨578, true, (86767/500000)⟩, ⟨357, true, (15269/100000)⟩, ⟨345, true, (64647/500000)⟩, ⟨358, true, (145883/1000000)⟩, ⟨15, true, (130067/1000000)⟩, ⟨489, true, (332733/1000000)⟩, ⟨149, true, (310349/1000000)⟩, ⟨139, true, (194581/500000)⟩, ⟨247, true, (78169/250000)⟩, ⟨237, true, (327791/1000000)⟩, ⟨48, true, (68013/200000)⟩, ⟨25, true, (104947/250000)⟩, ⟨135, true, (705881/1000000)⟩, ⟨249, true, (141097/200000)⟩, ⟨58, true, (741623/1000000)⟩, ⟨35, true, (705881/1000000)⟩, ⟨167, true, (6177/40000)⟩, ⟨367, true, (106031/1000000)⟩, ⟨137, true, (188703/500000)⟩, ⟨378, true, (7559/50000)⟩, ⟨78, true, (98509/250000)⟩, ⟨56, false, (532149/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 24, 25, 27, 28, 29, 31, 33, 34, 38, 39, 40, 43, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 61, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [55, 22, 75, 11, 25, 33], ⟨157, true, (19511/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 23, 76, 12, 75, 29, 61], ⟨179, true, (15553/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [47, 40, 14, 22, 37, 26, 23], ⟨568, true, (5033/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 68, 20, 23, 34, 70, 29], ⟨468, true, (77143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [58, 69, 21, 24, 45, 44, 60], ⟨678, true, (35493/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 64, 17, 80, 41, 21], ⟨357, true, (152753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 65, 18, 81, 37, 69, 2], ⟨478, true, (18361/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [49, 66, 19, 82, 42, 4], ⟨578, true, (173587/1000000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (173587/1000000)⟩, ⟨478, true, (18361/125000)⟩, ⟨357, true, (152753/1000000)⟩, ⟨678, true, (35493/250000)⟩, ⟨468, true, (77143/500000)⟩, ⟨568, true, (5033/20000)⟩, ⟨179, true, (15553/125000)⟩, ⟨157, true, (19511/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [61, 5, 81, 17, 61], ⟨56, false, (106369/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [62, 1, 50, 84, 62], ⟨78, false, (152477/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 83, 22, 88, 40, 82], ⟨236, true, (128801/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 68, 25, 26, 40, 73, 4], ⟨467, true, (126753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [62, 69, 26, 27, 46, 39, 38], ⟨469, true, (358343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [63, 70, 27, 28, 32, 11, 69], ⟨679, true, (105689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 19, 80, 30, 15], ⟨156, false, (304763/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 14, 54, 9, 93, 47, 92], ⟨27, true, (46929/200000)⟩⟩]
def state81 : List Endpoint := [⟨27, true, (46929/200000)⟩, ⟨156, false, (304763/500000)⟩, ⟨679, true, (105689/1000000)⟩, ⟨469, true, (358343/1000000)⟩, ⟨467, true, (126753/1000000)⟩, ⟨236, true, (128801/1000000)⟩, ⟨78, false, (152477/250000)⟩, ⟨56, false, (106369/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 15, 78, 80, 47, 51, 23], ⟨78, true, (49319/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 54, 76, 16, 41, 60, 61], ⟨378, true, (151261/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 74, 76, 10, 51, 61, 46], ⟨137, true, (37763/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 75, 77, 11, 35, 63, 84], ⟨367, true, (106079/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [66, 76, 78, 12, 25, 77, 20], ⟨167, true, (1933/12500)⟩⟩, ⟨.polynomial 103, [47, 70], ⟨148, true, (230981/1000000)⟩⟩, ⟨.polynomial 54, [2, 81], ⟨35, true, (705929/1000000)⟩⟩, ⟨.polynomial 55, [82, 18], ⟨58, true, (370911/500000)⟩⟩]
def state82 : List Endpoint := [⟨58, true, (370911/500000)⟩, ⟨35, true, (705929/1000000)⟩, ⟨148, true, (230981/1000000)⟩, ⟨167, true, (1933/12500)⟩, ⟨367, true, (106079/1000000)⟩, ⟨137, true, (37763/100000)⟩, ⟨378, true, (151261/1000000)⟩, ⟨78, true, (49319/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [92, 10], ⟨249, true, (705539/1000000)⟩⟩, ⟨.polynomial 57, [5, 84], ⟨135, true, (705929/1000000)⟩⟩, ⟨.polynomial 0, [10, 101, 95], ⟨25, true, (84129/200000)⟩⟩, ⟨.polynomial 58, [103, 100, 23], ⟨48, true, (170143/500000)⟩⟩, ⟨.polynomial 62, [17, 98, 44], ⟨235, true, (389981/1000000)⟩⟩, ⟨.polynomial 63, [18, 97, 9], ⟨237, true, (8197/25000)⟩⟩, ⟨.polynomial 64, [101, 98, 18], ⟨247, true, (312753/1000000)⟩⟩, ⟨.polynomial 105, [99, 45, 26], ⟨278, true, (89523/250000)⟩⟩]
def state83 : List Endpoint := [⟨278, true, (89523/250000)⟩, ⟨247, true, (312753/1000000)⟩, ⟨237, true, (8197/25000)⟩, ⟨235, true, (389981/1000000)⟩, ⟨48, true, (170143/500000)⟩, ⟨25, true, (84129/200000)⟩, ⟨135, true, (705929/1000000)⟩, ⟨249, true, (705539/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨278, true, (89523/250000)⟩, ⟨247, true, (312753/1000000)⟩, ⟨237, true, (8197/25000)⟩, ⟨235, true, (389981/1000000)⟩, ⟨48, true, (170143/500000)⟩, ⟨25, true, (84129/200000)⟩, ⟨135, true, (705929/1000000)⟩, ⟨249, true, (705539/1000000)⟩, ⟨58, true, (370911/500000)⟩, ⟨35, true, (705929/1000000)⟩, ⟨148, true, (230981/1000000)⟩, ⟨167, true, (1933/12500)⟩, ⟨367, true, (106079/1000000)⟩, ⟨137, true, (37763/100000)⟩, ⟨378, true, (151261/1000000)⟩, ⟨78, true, (49319/125000)⟩, ⟨469, true, (358343/1000000)⟩, ⟨78, false, (152477/250000)⟩, ⟨56, false, (106369/200000)⟩, ⟨478, true, (18361/125000)⟩, ⟨357, true, (152753/1000000)⟩, ⟨568, true, (5033/20000)⟩, ⟨179, true, (15553/125000)⟩, ⟨157, true, (19511/200000)⟩, ⟨169, true, (203569/1000000)⟩, ⟨135, false, (435353/500000)⟩, ⟨134, false, (71647/100000)⟩, ⟨59, true, (13993/100000)⟩, ⟨89, true, (64729/125000)⟩, ⟨18, true, (322777/1000000)⟩, ⟨568, false, (456263/1000000)⟩, ⟨56, true, (5113/15625)⟩, ⟨45, true, (327041/1000000)⟩, ⟨379, true, (66791/500000)⟩, ⟨356, true, (8409/50000)⟩, ⟨38, true, (105247/1000000)⟩, ⟨345, true, (64647/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 23, 25, 26, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 45, 48, 50, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 66, [20, 33, 52], ⟨359, true, (75867/200000)⟩⟩, ⟨.polynomial 68, [61, 60, 25], ⟨139, true, (389569/1000000)⟩⟩, ⟨.polynomial 69, [58, 57, 24], ⟨149, true, (38803/125000)⟩⟩, ⟨.polynomial 70, [22, 58, 53], ⟨489, true, (41611/125000)⟩⟩, ⟨.polynomial 71, [27, 57, 15], ⟨156, true, (69039/200000)⟩⟩, ⟨.polynomial 3, [77, 13, 10, 40, 54], ⟨28, true, (6461/50000)⟩⟩, ⟨.polynomial 5, [14, 74, 33, 35, 52], ⟨15, true, (130241/1000000)⟩⟩, ⟨.polynomial 9, [43, 44, 68, 13, 33], ⟨358, true, (36491/250000)⟩⟩]
def state84 : List Endpoint := [⟨358, true, (36491/250000)⟩, ⟨15, true, (130241/1000000)⟩, ⟨28, true, (6461/50000)⟩, ⟨156, true, (69039/200000)⟩, ⟨489, true, (41611/125000)⟩, ⟨149, true, (38803/125000)⟩, ⟨139, true, (389569/1000000)⟩, ⟨359, true, (75867/200000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 92, [17, 65, 40, 0, 55], ⟨345, true, (32341/250000)⟩⟩, ⟨.polynomial 73, [2, 29, 78, 15, 58], ⟨157, true, (61/625)⟩⟩, ⟨.polynomial 93, [19, 63, 79, 44, 28], ⟨357, true, (152849/1000000)⟩⟩, ⟨.polynomial 94, [80, 32, 19, 64, 29], ⟨578, true, (173721/1000000)⟩⟩, ⟨.polynomial 106, [43, 50, 79, 46, 42], ⟨36, true, (116813/1000000)⟩⟩, ⟨.polynomial 75, [44, 64, 80, 8, 43], ⟨16, true, (6853/50000)⟩⟩, ⟨.polynomial 17, [15, 64, 14, 69, 56], ⟨279, true, (2579/15625)⟩⟩, ⟨.polynomial 107, [9, 7, 23, 81, 60], ⟨38, true, (3291/31250)⟩⟩]
def state85 : List Endpoint := [⟨38, true, (3291/31250)⟩, ⟨279, true, (2579/15625)⟩, ⟨16, true, (6853/50000)⟩, ⟨36, true, (116813/1000000)⟩, ⟨578, true, (173721/1000000)⟩, ⟨357, true, (152849/1000000)⟩, ⟨157, true, (61/625)⟩, ⟨345, true, (32341/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 76, [70, 3, 14, 47, 15, 2, 41], ⟨69, true, (109299/500000)⟩⟩, ⟨.polynomial 77, [70, 1, 29, 25, 6, 84, 34], ⟨356, true, (168387/1000000)⟩⟩, ⟨.polynomial 80, [90, 13, 21, 4, 23, 78, 67], ⟨126, true, (142241/1000000)⟩⟩, ⟨.polynomial 97, [91, 40, 22, 86, 24, 57, 68], ⟨268, true, (123307/1000000)⟩⟩, ⟨.polynomial 99, [30, 79, 57, 36, 81, 44, 46], ⟨689, true, (206989/1000000)⟩⟩, ⟨.polynomial 33, [52, 71, 74, 49, 90, 0, 61], ⟨67, true, (8843/62500)⟩⟩, ⟨.polynomial 82, [9, 0, 34], ⟨37, true, (18219/50000)⟩⟩, ⟨.polynomial 36, [92, 1, 76], ⟨56, true, (5117/15625)⟩⟩]
def state86 : List Endpoint := [⟨56, true, (5117/15625)⟩, ⟨37, true, (18219/50000)⟩, ⟨67, true, (8843/62500)⟩, ⟨689, true, (206989/1000000)⟩, ⟨268, true, (123307/1000000)⟩, ⟨126, true, (142241/1000000)⟩, ⟨356, true, (168387/1000000)⟩, ⟨69, true, (109299/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 83, [0, 71, 91], ⟨568, false, (456007/1000000)⟩⟩, ⟨.polynomial 101, [92, 8, 4], ⟨89, true, (518587/1000000)⟩⟩, ⟨.polynomial 85, [84, 82, 16], ⟨145, true, (709/2500)⟩⟩, ⟨.polynomial 47, [17, 80, 38], ⟨156, true, (8631/25000)⟩⟩, ⟨.polynomial 52, [1], ⟨134, false, (1791/2500)⟩⟩, ⟨.polynomial 53, [20], ⟨135, false, (217659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 12, 6, 17, 98, 28, 84], ⟨169, true, (6369/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 20, 100, 8, 24, 37], ⟨157, true, (48807/500000)⟩⟩]
def state87 : List Endpoint := [⟨157, true, (48807/500000)⟩, ⟨169, true, (6369/31250)⟩, ⟨135, false, (217659/250000)⟩, ⟨134, false, (1791/2500)⟩, ⟨156, true, (8631/25000)⟩, ⟨145, true, (709/2500)⟩, ⟨89, true, (518587/1000000)⟩, ⟨568, false, (456007/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨157, true, (48807/500000)⟩, ⟨169, true, (6369/31250)⟩, ⟨135, false, (217659/250000)⟩, ⟨134, false, (1791/2500)⟩, ⟨156, true, (8631/25000)⟩, ⟨89, true, (518587/1000000)⟩, ⟨568, false, (456007/1000000)⟩, ⟨56, true, (5117/15625)⟩, ⟨37, true, (18219/50000)⟩, ⟨67, true, (8843/62500)⟩, ⟨268, true, (123307/1000000)⟩, ⟨126, true, (142241/1000000)⟩, ⟨356, true, (168387/1000000)⟩, ⟨69, true, (109299/500000)⟩, ⟨38, true, (3291/31250)⟩, ⟨279, true, (2579/15625)⟩, ⟨36, true, (116813/1000000)⟩, ⟨578, true, (173721/1000000)⟩, ⟨357, true, (152849/1000000)⟩, ⟨345, true, (32341/250000)⟩, ⟨358, true, (36491/250000)⟩, ⟨489, true, (41611/125000)⟩, ⟨149, true, (38803/125000)⟩, ⟨139, true, (389569/1000000)⟩, ⟨247, true, (312753/1000000)⟩, ⟨237, true, (8197/25000)⟩, ⟨48, true, (170143/500000)⟩, ⟨25, true, (84129/200000)⟩, ⟨249, true, (705539/1000000)⟩, ⟨58, true, (370911/500000)⟩, ⟨35, true, (705929/1000000)⟩, ⟨367, true, (106079/1000000)⟩, ⟨137, true, (37763/100000)⟩, ⟨378, true, (151261/1000000)⟩, ⟨78, true, (49319/125000)⟩, ⟨56, false, (106369/200000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 28, 29, 30, 33, 34, 36, 37, 39, 40, 41, 44, 45, 46, 47, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [47, 18, 66, 8, 65, 23, 52], ⟨179, true, (124467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [39, 32, 10, 17, 30, 21, 18], ⟨568, true, (251829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [48, 58, 15, 18, 28, 60, 23], ⟨468, true, (154417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [49, 59, 16, 19, 37, 36, 51], ⟨678, true, (142091/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [39, 55, 13, 70, 34, 16], ⟨357, true, (30577/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 56, 14, 71, 31, 60, 2], ⟨478, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [41, 57, 15, 72, 35, 4], ⟨578, true, (21719/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [52, 5, 71, 14, 52], ⟨56, false, (265833/500000)⟩⟩]
def state88 : List Endpoint := [⟨56, false, (265833/500000)⟩, ⟨578, true, (21719/125000)⟩, ⟨478, true, (7349/50000)⟩, ⟨357, true, (30577/200000)⟩, ⟨678, true, (142091/1000000)⟩, ⟨468, true, (154417/1000000)⟩, ⟨568, true, (251829/1000000)⟩, ⟨179, true, (124467/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 1, 42, 74, 53], ⟨78, false, (609743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 73, 18, 78, 34, 72], ⟨236, true, (16103/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [53, 59, 20, 21, 34, 64, 4], ⟨467, true, (126797/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 60, 21, 22, 39, 33, 32], ⟨469, true, (358437/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [55, 61, 22, 23, 27, 11, 60], ⟨679, true, (2643/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 13, 45, 8, 82, 40, 81], ⟨27, true, (29389/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 62, 64, 7, 26, 51, 70], ⟨367, true, (106107/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [54, 63, 65, 8, 19, 64, 16], ⟨167, true, (30953/200000)⟩⟩]
def state89 : List Endpoint := [⟨167, true, (30953/200000)⟩, ⟨367, true, (106107/1000000)⟩, ⟨27, true, (29389/125000)⟩, ⟨679, true, (2643/25000)⟩, ⟨469, true, (358437/1000000)⟩, ⟨467, true, (126797/1000000)⟩, ⟨236, true, (16103/125000)⟩, ⟨78, false, (609743/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨167, true, (30953/200000)⟩, ⟨367, true, (106107/1000000)⟩, ⟨27, true, (29389/125000)⟩, ⟨679, true, (2643/25000)⟩, ⟨469, true, (358437/1000000)⟩, ⟨467, true, (126797/1000000)⟩, ⟨236, true, (16103/125000)⟩, ⟨78, false, (609743/1000000)⟩, ⟨56, false, (265833/500000)⟩, ⟨478, true, (7349/50000)⟩, ⟨678, true, (142091/1000000)⟩, ⟨468, true, (154417/1000000)⟩, ⟨568, true, (251829/1000000)⟩, ⟨179, true, (124467/1000000)⟩, ⟨157, true, (48807/500000)⟩, ⟨169, true, (6369/31250)⟩, ⟨134, false, (1791/2500)⟩, ⟨89, true, (518587/1000000)⟩, ⟨568, false, (456007/1000000)⟩, ⟨56, true, (5117/15625)⟩, ⟨268, true, (123307/1000000)⟩, ⟨356, true, (168387/1000000)⟩, ⟨38, true, (3291/31250)⟩, ⟨345, true, (32341/250000)⟩, ⟨489, true, (41611/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 28, 30, 35, 37, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 103, [24, 31], ⟨148, true, (231089/1000000)⟩⟩, ⟨.polynomial 54, [2, 39], ⟨35, true, (705957/1000000)⟩⟩, ⟨.polynomial 55, [40, 12], ⟨58, true, (741941/1000000)⟩⟩, ⟨.polynomial 56, [47, 6], ⟨249, true, (70557/100000)⟩⟩, ⟨.polynomial 57, [5, 42], ⟨135, true, (705957/1000000)⟩⟩, ⟨.polynomial 0, [7, 55, 50], ⟨25, true, (52639/125000)⟩⟩, ⟨.polynomial 58, [57, 55, 17], ⟨48, true, (340417/1000000)⟩⟩, ⟨.polynomial 62, [13, 53, 28], ⟨235, true, (390211/1000000)⟩⟩]
def state90 : List Endpoint := [⟨235, true, (390211/1000000)⟩, ⟨48, true, (340417/1000000)⟩, ⟨25, true, (52639/125000)⟩, ⟨135, true, (705957/1000000)⟩, ⟨249, true, (70557/100000)⟩, ⟨58, true, (741941/1000000)⟩, ⟨35, true, (705957/1000000)⟩, ⟨148, true, (231089/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [55, 52, 13], ⟨247, true, (312797/1000000)⟩⟩, ⟨.polynomial 105, [53, 29, 19], ⟨278, true, (179199/500000)⟩⟩, ⟨.polynomial 69, [50, 49, 23], ⟨149, true, (310467/1000000)⟩⟩, ⟨.polynomial 70, [20, 50, 46], ⟨489, true, (16649/50000)⟩⟩, ⟨.polynomial 71, [26, 50, 12], ⟨156, true, (345379/1000000)⟩⟩, ⟨.polynomial 3, [65, 10, 7, 35, 47], ⟨28, true, (3233/25000)⟩⟩, ⟨.polynomial 9, [37, 39, 57, 9, 30], ⟨358, true, (146011/1000000)⟩⟩, ⟨.polynomial 93, [13, 53, 65, 36, 23], ⟨357, true, (152941/1000000)⟩⟩]
def state91 : List Endpoint := [⟨357, true, (152941/1000000)⟩, ⟨358, true, (146011/1000000)⟩, ⟨28, true, (3233/25000)⟩, ⟨156, true, (345379/1000000)⟩, ⟨489, true, (16649/50000)⟩, ⟨149, true, (310467/1000000)⟩, ⟨278, true, (179199/500000)⟩, ⟨247, true, (312797/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 94, [66, 28, 13, 54, 24], ⟨578, true, (21729/125000)⟩⟩, ⟨.polynomial 106, [36, 43, 66, 38, 35], ⟨36, true, (23397/200000)⟩⟩, ⟨.polynomial 75, [37, 54, 67, 5, 36], ⟨16, true, (137227/1000000)⟩⟩, ⟨.polynomial 17, [10, 54, 9, 58, 49], ⟨279, true, (82571/500000)⟩⟩, ⟨.polynomial 107, [6, 5, 17, 68, 53], ⟨38, true, (2107/20000)⟩⟩, ⟨.polynomial 77, [59, 0, 22, 18, 5, 70, 28], ⟨356, true, (168507/1000000)⟩⟩, ⟨.polynomial 80, [74, 9, 14, 3, 16, 64, 56], ⟨126, true, (7121/50000)⟩⟩, ⟨.polynomial 97, [75, 35, 15, 72, 17, 49, 57], ⟨268, true, (30853/250000)⟩⟩]
def state92 : List Endpoint := [⟨268, true, (30853/250000)⟩, ⟨126, true, (7121/50000)⟩, ⟨356, true, (168507/1000000)⟩, ⟨38, true, (2107/20000)⟩, ⟨279, true, (82571/500000)⟩, ⟨16, true, (137227/1000000)⟩, ⟨36, true, (23397/200000)⟩, ⟨578, true, (21729/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨268, true, (30853/250000)⟩, ⟨126, true, (7121/50000)⟩, ⟨356, true, (168507/1000000)⟩, ⟨279, true, (82571/500000)⟩, ⟨16, true, (137227/1000000)⟩, ⟨36, true, (23397/200000)⟩, ⟨578, true, (21729/125000)⟩, ⟨357, true, (152941/1000000)⟩, ⟨358, true, (146011/1000000)⟩, ⟨489, true, (16649/50000)⟩, ⟨149, true, (310467/1000000)⟩, ⟨247, true, (312797/1000000)⟩, ⟨48, true, (340417/1000000)⟩, ⟨135, true, (705957/1000000)⟩, ⟨249, true, (70557/100000)⟩, ⟨58, true, (741941/1000000)⟩, ⟨35, true, (705957/1000000)⟩, ⟨148, true, (231089/1000000)⟩, ⟨367, true, (106107/1000000)⟩, ⟨469, true, (358437/1000000)⟩, ⟨236, true, (16103/125000)⟩, ⟨56, false, (265833/500000)⟩, ⟨179, true, (124467/1000000)⟩, ⟨169, true, (6369/31250)⟩, ⟨134, false, (1791/2500)⟩, ⟨89, true, (518587/1000000)⟩, ⟨56, true, (5117/15625)⟩, ⟨138, true, (301077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 19, 20, 21, 22, 23, 25, 28, 30, 32, 37, 39, 40, 41, 43, 49, 51, 52, 53, 56, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 73, 74] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 99, [17, 38, 27, 19, 39, 23, 24], ⟨689, true, (103547/500000)⟩⟩, ⟨.polynomial 32, [14, 33, 28, 35, 9, 23, 31], ⟨379, true, (133631/1000000)⟩⟩, ⟨.polynomial 33, [28, 34, 37, 27, 46, 1, 31], ⟨67, true, (70819/500000)⟩⟩, ⟨.polynomial 38, [7, 46, 36], ⟨18, true, (323227/1000000)⟩⟩, ⟨.polynomial 40, [24, 46, 6], ⟨235, true, (390331/1000000)⟩⟩, ⟨.polynomial 41, [46, 8, 39], ⟨259, true, (175571/500000)⟩⟩, ⟨.polynomial 43, [13, 4, 40], ⟨359, true, (94893/250000)⟩⟩, ⟨.polynomial 53, [20], ⟨345, false, (294043/1000000)⟩⟩]
def state93 : List Endpoint := [⟨345, false, (294043/1000000)⟩, ⟨359, true, (94893/250000)⟩, ⟨259, true, (175571/500000)⟩, ⟨235, true, (390331/1000000)⟩, ⟨18, true, (323227/1000000)⟩, ⟨67, true, (70819/500000)⟩, ⟨379, true, (133631/1000000)⟩, ⟨689, true, (103547/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 26, 5, 13, 23, 16, 14], ⟨568, true, (125967/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [30, 44, 6, 53, 25, 11], ⟨357, true, (76481/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [41, 43, 10, 11, 24, 20, 19], ⟨469, true, (89623/250000)⟩⟩]
def state94 : List Endpoint := [⟨469, true, (89623/250000)⟩, ⟨357, true, (76481/500000)⟩, ⟨568, true, (125967/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-340417/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-741941/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-323227/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-390331/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-70557/100000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-175571/500000),[])]
def factor6 : Polynomial := [((-705957/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-94893/250000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-705957/1000000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-76481/500000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-312797/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-89623/250000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310467/1000000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-125967/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (340417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((340417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (741941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((741941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (323227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((323227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (390331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((390331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (70557/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((70557/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (175571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((175571/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (294043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((294043/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (94893/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((94893/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (705957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((705957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (76481/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((76481/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := hb (⟨247, true, (312797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((312797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (89623/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((89623/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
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
  · have he := hb (⟨149, true, (310467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (125967/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((125967/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(138317/250000)), ((31/251),(121541/250000)), ((610827/1000000),(220/251)), ((443993/1000000),(220/251)), ((610827/1000000),(220/251)), ((111683/250000),(220/251)), ((41309/125000),(349731/500000)), ((43301/200000),(56183/100000)), ((498021/1000000),(18037/25000)), ((109317/200000),(841123/1000000)), ((40881/50000),1), ((31/251),(343787/1000000)), ((31/251),(496923/1000000)), ((755837/1000000),1)]

def box0 : Box := [((31/251),(138317/250000)), ((31/251),(121541/250000)), ((128459/250000),(220/251)), ((426459/1000000),(220/251)), ((233003/500000),(220/251)), ((111683/250000),(220/251)), ((145329/500000),(35161/50000)), ((43301/200000),(56949/100000)), ((498021/1000000),(365241/500000)), ((522851/1000000),(220/251)), ((163467/200000),1), ((31/251),(412243/1000000)), ((31/251),(505687/1000000)), ((30181/40000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(426459/1000000)⟩, ⟨1,10,true,(163467/200000)⟩, ⟨1,11,false,(412243/1000000)⟩, ⟨2,0,false,(138317/250000)⟩, ⟨2,5,true,(111683/250000)⟩, ⟨3,1,false,(121541/250000)⟩, ⟨3,2,true,(128459/250000)⟩, ⟨4,13,true,(30181/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(138317/250000)), ((31/251),(121541/250000)), ((128459/250000),(220/251)), ((426459/1000000),(220/251)), ((1979/4000),(220/251)), ((111683/250000),(220/251)), ((8053/25000),(140263/200000)), ((43301/200000),(56949/100000)), ((498021/1000000),(723533/1000000)), ((525063/1000000),(220/251)), ((163467/200000),1), ((31/251),(412243/1000000)), ((31/251),(496923/1000000)), ((30181/40000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(470901/1000000)⟩, ⟨6,4,true,(476603/1000000)⟩, ⟨7,12,false,(496923/1000000)⟩, ⟨8,4,true,(1979/4000)⟩, ⟨9,6,true,(8053/25000)⟩, ⟨10,8,false,(723533/1000000)⟩, ⟨11,9,true,(525063/1000000)⟩, ⟨12,6,false,(140263/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(138317/250000)), ((31/251),(121541/250000)), ((610827/1000000),(220/251)), ((88791/200000),(220/251)), ((610827/1000000),(220/251)), ((111683/250000),(220/251)), ((8053/25000),(140263/200000)), ((43301/200000),(563007/1000000)), ((498021/1000000),(18037/25000)), ((539093/1000000),(841123/1000000)), ((40881/50000),1), ((31/251),(412243/1000000)), ((31/251),(496923/1000000)), ((30181/40000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(841123/1000000)⟩, ⟨14,9,true,(539093/1000000)⟩, ⟨15,7,false,(563007/1000000)⟩, ⟨16,4,true,(610827/1000000)⟩, ⟨16,8,false,(18037/25000)⟩, ⟨17,2,true,(610827/1000000)⟩, ⟨0,3,true,(88791/200000)⟩, ⟨1,10,true,(40881/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(138317/250000)), ((31/251),(121541/250000)), ((610827/1000000),(220/251)), ((443993/1000000),(220/251)), ((610827/1000000),(220/251)), ((111683/250000),(220/251)), ((41309/125000),(349731/500000)), ((43301/200000),(56183/100000)), ((498021/1000000),(18037/25000)), ((546569/1000000),(841123/1000000)), ((40881/50000),1), ((31/251),(343787/1000000)), ((31/251),(496923/1000000)), ((755837/1000000),1)]
def cutGroup3 : List Cut := [⟨1,11,false,(343787/1000000)⟩, ⟨18,13,true,(755819/1000000)⟩, ⟨9,6,true,(41309/125000)⟩, ⟨14,9,true,(546569/1000000)⟩, ⟨15,7,false,(56183/100000)⟩, ⟨19,6,false,(349731/500000)⟩, ⟨0,3,true,(443993/1000000)⟩, ⟨18,13,true,(755837/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨14,9,true,(109317/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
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
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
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
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  exact coordinate_bounds p hbox hs hstate94


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-16922512434907/62750000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1110121645263/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-97642937101/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((5269769277/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((28377019/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((391637442909/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14734601065093/62750000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((5989743123997/125500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-25067574017/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((300022001241/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-324353269131/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((16097142483289/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((16217044527277/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((170863706035039/251000000000000))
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((165691852035039/251000000000000))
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51428155113/63001000000)⟩, ⟨347, false, (27444058443/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (165691852035039/251000000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (19064793325523/31375000000000)⟩, ⟨45, false, (170863706035039/251000000000000)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13176244577/15750250000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (107019570155901/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (14734601065093/62750000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (111350099201/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (3583539643/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (43479832303/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43479832303/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (13176244577/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((13176244577/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (94874031/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((94874031/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (554629072097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((554629072097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (8717053/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((8717053/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (138326649844099/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((138326649844099/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51428155113/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51428155113/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (27444058443/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((27444058443/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51075006647/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51075006647/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51428155113/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51428155113/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (165691852035039/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((165691852035039/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (19064793325523/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((19064793325523/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (170863706035039/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((170863706035039/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52266557863/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52266557863/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13176244577/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13176244577/15750250000))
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
    floor_seed hs (5,1,8) true (107019570155901/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-107019570155901/251000000000000))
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (6970447/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-6970447/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (14734601065093/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14734601065093/62750000000000))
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
    floor_seed hs (2,4,1) true (111350099201/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-111350099201/250000000000))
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
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (3583539643/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3583539643/31500500000))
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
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
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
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
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 86, 67], ⟨25, true, (299761/1000000)⟩⟩, ⟨.polynomial 1, [68, 65, 40], ⟨125, true, (210407/500000)⟩⟩, ⟨.polynomial 2, [99, 90, 98, 95, 30], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [100, 88, 2, 95, 29], ⟨28, true, (52721/500000)⟩⟩, ⟨.polynomial 4, [97, 84, 96, 91, 26], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [90, 87, 89, 88, 25], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [82, 75, 81, 76, 19], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [80, 75, 79, 5, 25], ⟨126, true, (61017/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (61017/500000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (52721/500000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (210407/500000)⟩, ⟨25, true, (299761/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 64, 101, 84, 27], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [69, 61, 67, 66, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [3, 51, 79, 68, 20], ⟨248, true, (114351/1000000)⟩⟩, ⟨.polynomial 11, [70, 52, 69, 54, 21], ⟨148, true, (3673/20000)⟩⟩, ⟨.polynomial 12, [105, 79, 98, 91, 40], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [99, 79, 98, 80, 41], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [8, 47, 99, 51, 17], ⟨59, true, (5579/50000)⟩⟩, ⟨.polynomial 15, [12, 52, 97, 72, 22], ⟨15, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (21567/200000)⟩, ⟨59, true, (5579/50000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (3673/20000)⟩, ⟨248, true, (114351/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 59, 98, 4, 16], ⟨14, true, (27513/200000)⟩⟩, ⟨.polynomial 17, [88, 47, 78, 59, 21], ⟨279, true, (137291/1000000)⟩⟩, ⟨.polynomial 18, [55, 9, 69, 103, 73, 101, 27], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 19, [54, 10, 67, 104, 74, 99, 39], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 20, [52, 19, 100, 18, 103, 88, 36], ⟨16, true, (113879/1000000)⟩⟩, ⟨.polynomial 21, [75, 88, 71, 19, 74, 89, 40], ⟨167, true, (48959/500000)⟩⟩, ⟨.polynomial 22, [76, 87, 70, 20, 73, 90, 41], ⟨169, true, (120891/1000000)⟩⟩, ⟨.polynomial 23, [53, 97, 64, 90, 65, 89, 38], ⟨478, true, (6461/62500)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (6461/62500)⟩, ⟨169, true, (120891/1000000)⟩, ⟨167, true, (48959/500000)⟩, ⟨16, true, (113879/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨279, true, (137291/1000000)⟩, ⟨14, true, (27513/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [111, 75, 59, 21, 9, 78, 33], ⟨69, true, (134413/1000000)⟩⟩, ⟨.polynomial 25, [14, 73, 66, 103, 94, 74, 38], ⟨346, true, (28843/250000)⟩⟩, ⟨.polynomial 26, [25, 70, 93, 9, 112, 99, 32], ⟨27, true, (73869/500000)⟩⟩, ⟨.polynomial 27, [11, 3, 110, 73, 112, 71, 30], ⟨47, true, (121491/1000000)⟩⟩, ⟨.polynomial 28, [119, 60, 73, 7, 117, 68, 50], ⟨146, true, (26099/200000)⟩⟩, ⟨.polynomial 29, [19, 110, 114, 79, 20, 65, 55], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 30, [68, 78, 82, 65, 20, 7, 39], ⟨689, true, (37407/250000)⟩⟩, ⟨.polynomial 31, [88, 61, 83, 65, 21, 62, 34], ⟨379, true, (60361/500000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (60361/500000)⟩, ⟨689, true, (37407/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (26099/200000)⟩, ⟨47, true, (121491/1000000)⟩, ⟨27, true, (73869/500000)⟩, ⟨346, true, (28843/250000)⟩, ⟨69, true, (134413/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨379, true, (60361/500000)⟩, ⟨689, true, (37407/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (26099/200000)⟩, ⟨47, true, (121491/1000000)⟩, ⟨27, true, (73869/500000)⟩, ⟨346, true, (28843/250000)⟩, ⟨69, true, (134413/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (120891/1000000)⟩, ⟨167, true, (48959/500000)⟩, ⟨16, true, (113879/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨279, true, (137291/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (61017/500000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (52721/500000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (27444058443/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (165691852035039/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (19064793325523/31375000000000)⟩, ⟨45, false, (170863706035039/251000000000000)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13176244577/15750250000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 22, 23, 24, 27, 28, 33, 34, 35, 37, 38, 39, 40, 41, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 74, 75, 76, 77, 78, 79, 80, 82, 84, 86, 89, 90, 91, 92, 94, 95, 99, 100, 101, 103, 104, 108, 109, 110, 112, 114, 117, 118, 119, 121, 122, 125, 127, 128, 129] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [81, 46, 50, 13, 80, 1, 22], ⟨67, true, (20177/200000)⟩⟩, ⟨.polynomial 33, [6, 81, 70], ⟨25, true, (166869/500000)⟩⟩, ⟨.polynomial 34, [6, 82, 59], ⟨45, true, (307491/1000000)⟩⟩, ⟨.polynomial 35, [83, 2, 53], ⟨56, true, (57377/200000)⟩⟩, ⟨.polynomial 36, [84, 42, 19], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 37, [16, 82, 52], ⟨18, true, (299879/1000000)⟩⟩, ⟨.polynomial 38, [5, 83, 8], ⟨78, true, (289819/1000000)⟩⟩, ⟨.polynomial 39, [83, 77, 19], ⟨235, true, (320179/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨78, true, (289819/1000000)⟩, ⟨18, true, (299879/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (57377/200000)⟩, ⟨45, true, (307491/1000000)⟩, ⟨25, true, (166869/500000)⟩, ⟨67, true, (20177/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [77, 22, 56], ⟨259, true, (323291/1000000)⟩⟩, ⟨.polynomial 41, [38, 25, 61], ⟨137, false, (10193/15625)⟩⟩, ⟨.polynomial 42, [26, 10, 58], ⟨359, true, (68973/200000)⟩⟩, ⟨.polynomial 43, [73, 71, 21], ⟨137, true, (141959/500000)⟩⟩, ⟨.polynomial 44, [74, 71, 21], ⟨139, true, (306891/1000000)⟩⟩, ⟨.polynomial 45, [21, 66, 59], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 46, [66, 64, 24], ⟨156, true, (141959/500000)⟩⟩, ⟨.polynomial 47, [30, 63, 61], ⟨589, true, (317143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (317143/1000000)⟩, ⟨156, true, (141959/500000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (306891/1000000)⟩, ⟨137, true, (141959/500000)⟩, ⟨359, true, (68973/200000)⟩, ⟨137, false, (10193/15625)⟩, ⟨259, true, (323291/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 44], ⟨13, true, (13833/100000)⟩⟩, ⟨.polynomial 49, [66, 56], ⟨59, true, (113279/1000000)⟩⟩, ⟨.polynomial 50, [12, 13], ⟨17, true, (2173/20000)⟩⟩, ⟨.polynomial 51, [80, 9], ⟨378, true, (20217/200000)⟩⟩, ⟨.polynomial 52, [78], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 53, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 95, 105, 107, 66, 62], ⟨56, false, (595751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [67, 92, 103, 28, 110, 65], ⟨37, false, (627687/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨56, false, (595751/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (20217/200000)⟩, ⟨17, true, (2173/20000)⟩, ⟨59, true, (113279/1000000)⟩, ⟨13, true, (13833/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 93, 104, 29, 45, 62], ⟨78, false, (62601/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 94, 105, 30, 109, 17], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 32, 109, 46, 7, 14, 81], ⟨167, true, (58191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 39, 23, 47, 105, 14, 78], ⟨169, true, (2547/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 87, 35, 48, 110, 92, 14], ⟨468, true, (8643/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [70, 88, 36, 49, 108, 46, 13], ⟨568, true, (25437/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 89, 37, 50, 23, 10, 76], ⟨678, true, (116373/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 88, 111, 35, 109, 85, 82], ⟨179, true, (11841/100000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (11841/100000)⟩, ⟨678, true, (116373/1000000)⟩, ⟨568, true, (25437/125000)⟩, ⟨468, true, (8643/62500)⟩, ⟨169, true, (2547/15625)⟩, ⟨167, true, (58191/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (62601/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 82, 31, 112, 114, 88, 3], ⟨478, true, (25821/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [10, 83, 32, 113, 112, 3], ⟨578, true, (17513/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [71, 81, 111, 45, 31, 92, 90], ⟨456, true, (142463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 112, 34, 122, 110, 109], ⟨236, true, (15079/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 1, 106, 109, 107, 27], ⟨269, true, (143317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 40, 56, 110, 111, 101, 98], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 85, 105, 57, 110, 93, 5], ⟨467, true, (119771/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [71, 86, 106, 58, 110, 93, 25], ⟨469, true, (41021/125000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (41021/125000)⟩, ⟨467, true, (119771/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨269, true, (143317/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨456, true, (142463/1000000)⟩, ⟨578, true, (17513/125000)⟩, ⟨478, true, (25821/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (41021/125000)⟩, ⟨467, true, (119771/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨269, true, (143317/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨578, true, (17513/125000)⟩, ⟨179, true, (11841/100000)⟩, ⟨568, true, (25437/125000)⟩, ⟨468, true, (8643/62500)⟩, ⟨169, true, (2547/15625)⟩, ⟨167, true, (58191/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (62601/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (113279/1000000)⟩, ⟨13, true, (13833/100000)⟩, ⟨156, true, (141959/500000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (306891/1000000)⟩, ⟨137, true, (141959/500000)⟩, ⟨359, true, (68973/200000)⟩, ⟨18, true, (299879/1000000)⟩, ⟨56, true, (57377/200000)⟩, ⟨45, true, (307491/1000000)⟩, ⟨25, true, (166869/500000)⟩, ⟨379, true, (60361/500000)⟩, ⟨689, true, (37407/250000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (27444058443/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (165691852035039/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (170863706035039/251000000000000)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 25, 26, 27, 28, 29, 34, 36, 37, 38, 40, 41, 52, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114, 117, 118, 119, 120, 122, 123, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [41, 28, 3, 71, 83, 23, 78], ⟨16, true, (126827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [40, 19, 67, 30, 85, 27, 84], ⟨26, true, (118543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 60, 23, 13, 86, 28, 85], ⟨27, true, (8549/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [41, 57, 5, 69, 30, 9, 56], ⟨679, true, (25719/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [41, 13, 68, 70, 71, 26], ⟨356, true, (7001/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [42, 14, 69, 71, 44, 62], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 64, 66, 68, 88, 30, 5], ⟨67, true, (131111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 65, 67, 69, 88, 86, 30], ⟨78, true, (351951/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (351951/1000000)⟩, ⟨67, true, (131111/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨356, true, (7001/50000)⟩, ⟨679, true, (25719/250000)⟩, ⟨27, true, (8549/50000)⟩, ⟨26, true, (118543/1000000)⟩, ⟨16, true, (126827/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 66, 68, 70, 16, 15, 62], ⟨678, true, (3721/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 19, 65, 67, 39, 74, 11], ⟨378, true, (137409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [43, 6, 65, 66, 71, 18, 29], ⟨478, true, (26219/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 64, 66, 16, 78, 76, 31], ⟨137, true, (68117/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 65, 67, 17, 7, 14, 76], ⟨367, true, (20399/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 66, 68, 18, 31, 67, 22], ⟨167, true, (132939/1000000)⟩⟩, ⟨.polynomial 54, [1, 70], ⟨35, true, (140369/200000)⟩⟩, ⟨.polynomial 55, [71, 6], ⟨58, true, (359461/500000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (359461/500000)⟩, ⟨35, true, (140369/200000)⟩, ⟨167, true, (132939/1000000)⟩, ⟨367, true, (20399/200000)⟩, ⟨137, true, (68117/200000)⟩, ⟨478, true, (26219/200000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨678, true, (3721/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [88, 12], ⟨249, true, (351363/500000)⟩⟩, ⟨.polynomial 57, [4, 73], ⟨135, true, (140369/200000)⟩⟩, ⟨.polynomial 0, [15, 98, 91], ⟨25, true, (17849/50000)⟩⟩, ⟨.polynomial 58, [101, 96, 27], ⟨48, true, (5067/15625)⟩⟩, ⟨.polynomial 59, [100, 13, 76], ⟨56, true, (317111/1000000)⟩⟩, ⟨.polynomial 60, [69, 0, 98], ⟨568, false, (29149/62500)⟩⟩, ⟨.polynomial 61, [21, 99, 76], ⟨18, true, (312827/1000000)⟩⟩, ⟨.polynomial 62, [27, 97, 18], ⟨235, true, (88413/250000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (88413/250000)⟩, ⟨18, true, (312827/1000000)⟩, ⟨568, false, (29149/62500)⟩, ⟨56, true, (317111/1000000)⟩, ⟨48, true, (5067/15625)⟩, ⟨25, true, (17849/50000)⟩, ⟨135, true, (140369/200000)⟩, ⟨249, true, (351363/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [28, 96, 11], ⟨237, true, (315627/1000000)⟩⟩, ⟨.polynomial 64, [100, 97, 26], ⟨247, true, (305771/1000000)⟩⟩, ⟨.polynomial 65, [37, 53, 81], ⟨359, true, (70083/200000)⟩⟩, ⟨.polynomial 66, [93, 29, 81], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 67, [94, 92, 37], ⟨139, true, (21813/62500)⟩⟩, ⟨.polynomial 68, [89, 88, 35], ⟨149, true, (30441/100000)⟩⟩, ⟨.polynomial 69, [19, 89, 83], ⟨489, true, (63419/200000)⟩⟩, ⟨.polynomial 70, [89, 87, 17], ⟨156, true, (318939/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (318939/1000000)⟩, ⟨489, true, (63419/200000)⟩, ⟨149, true, (30441/100000)⟩, ⟨139, true, (21813/62500)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (70083/200000)⟩, ⟨247, true, (305771/1000000)⟩, ⟨237, true, (315627/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [88, 87, 28], ⟨569, true, (72219/250000)⟩⟩, ⟨.polynomial 3, [117, 17, 14, 64, 84], ⟨28, true, (28967/250000)⟩⟩, ⟨.polynomial 4, [19, 111, 65, 13, 82], ⟨36, true, (21927/200000)⟩⟩, ⟨.polynomial 5, [19, 113, 51, 12, 81], ⟨15, true, (11671/100000)⟩⟩, ⟨.polynomial 9, [106, 8, 104, 18, 51], ⟨358, true, (70851/500000)⟩⟩, ⟨.polynomial 72, [106, 98, 105, 100, 51], ⟨148, true, (43967/200000)⟩⟩, ⟨.polynomial 12, [23, 111, 118, 14, 90], ⟨357, true, (71131/500000)⟩⟩, ⟨.polynomial 73, [3, 0, 119, 21, 90], ⟨157, true, (93411/1000000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (93411/1000000)⟩, ⟨357, true, (71131/500000)⟩, ⟨148, true, (43967/200000)⟩, ⟨358, true, (70851/500000)⟩, ⟨15, true, (11671/100000)⟩, ⟨36, true, (21927/200000)⟩, ⟨28, true, (28967/250000)⟩, ⟨569, true, (72219/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨157, true, (93411/1000000)⟩, ⟨357, true, (71131/500000)⟩, ⟨148, true, (43967/200000)⟩, ⟨358, true, (70851/500000)⟩, ⟨15, true, (11671/100000)⟩, ⟨36, true, (21927/200000)⟩, ⟨28, true, (28967/250000)⟩, ⟨569, true, (72219/250000)⟩, ⟨156, true, (318939/1000000)⟩, ⟨489, true, (63419/200000)⟩, ⟨149, true, (30441/100000)⟩, ⟨139, true, (21813/62500)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (70083/200000)⟩, ⟨247, true, (305771/1000000)⟩, ⟨237, true, (315627/1000000)⟩, ⟨18, true, (312827/1000000)⟩, ⟨568, false, (29149/62500)⟩, ⟨56, true, (317111/1000000)⟩, ⟨48, true, (5067/15625)⟩, ⟨25, true, (17849/50000)⟩, ⟨135, true, (140369/200000)⟩, ⟨249, true, (351363/500000)⟩, ⟨58, true, (359461/500000)⟩, ⟨35, true, (140369/200000)⟩, ⟨167, true, (132939/1000000)⟩, ⟨367, true, (20399/200000)⟩, ⟨137, true, (68117/200000)⟩, ⟨478, true, (26219/200000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨78, true, (351951/1000000)⟩, ⟨67, true, (131111/1000000)⟩, ⟨27, true, (8549/50000)⟩, ⟨26, true, (118543/1000000)⟩, ⟨469, true, (41021/125000)⟩, ⟨236, true, (15079/125000)⟩, ⟨179, true, (11841/100000)⟩, ⟨169, true, (2547/15625)⟩, ⟨78, false, (62601/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (13833/100000)⟩, ⟨45, true, (307491/1000000)⟩, ⟨379, true, (60361/500000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (27444058443/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (165691852035039/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (170863706035039/251000000000000)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 37, 38, 40, 44, 46, 49, 52, 53, 54, 55, 57, 65, 67, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 108, 109, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [21, 72, 3, 74, 46], ⟨345, true, (783/6250)⟩⟩, ⟨.polynomial 75, [19, 67, 85, 9, 18], ⟨16, true, (7927/62500)⟩⟩, ⟨.polynomial 76, [17, 72, 16, 46, 54], ⟨279, true, (76061/500000)⟩⟩, ⟨.polynomial 77, [9, 6, 26, 86, 58], ⟨38, true, (51009/500000)⟩⟩, ⟨.polynomial 78, [73, 9, 15, 22, 17, 2, 55], ⟨69, true, (2947/15625)⟩⟩, ⟨.polynomial 79, [73, 1, 31, 28, 6, 89, 43], ⟨356, true, (153423/1000000)⟩⟩, ⟨.polynomial 80, [27, 39, 10, 41, 48, 87, 69], ⟨126, true, (62831/500000)⟩⟩, ⟨.polynomial 81, [79, 42, 10, 89, 84, 88, 47], ⟨268, true, (107993/1000000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (107993/1000000)⟩, ⟨126, true, (62831/500000)⟩, ⟨356, true, (153423/1000000)⟩, ⟨69, true, (2947/15625)⟩, ⟨38, true, (51009/500000)⟩, ⟨279, true, (76061/500000)⟩, ⟨16, true, (7927/62500)⟩, ⟨345, true, (783/6250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [26, 37, 92, 9, 31, 34, 47], ⟨568, true, (207317/1000000)⟩⟩, ⟨.polynomial 27, [13, 37, 25, 82, 32, 80, 55], ⟨47, true, (66493/500000)⟩⟩, ⟨.polynomial 28, [53, 76, 82, 8, 29, 18, 70], ⟨146, true, (32817/200000)⟩⟩, ⟨.polynomial 83, [13, 86, 23, 45, 88, 48, 52], ⟨689, true, (185353/1000000)⟩⟩, ⟨.polynomial 31, [33, 77, 24, 79, 15, 48, 58], ⟨379, true, (16411/125000)⟩⟩, ⟨.polynomial 84, [18, 44, 39], ⟨37, true, (342741/1000000)⟩⟩, ⟨.polynomial 34, [4, 100, 87], ⟨45, true, (159493/500000)⟩⟩, ⟨.polynomial 85, [75, 99, 6], ⟨56, false, (288089/500000)⟩⟩]
def state15 : List Endpoint := [⟨56, false, (288089/500000)⟩, ⟨45, true, (159493/500000)⟩, ⟨37, true, (342741/1000000)⟩, ⟨379, true, (16411/125000)⟩, ⟨689, true, (185353/1000000)⟩, ⟨146, true, (32817/200000)⟩, ⟨47, true, (66493/500000)⟩, ⟨568, true, (207317/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [14, 100, 82], ⟨18, true, (4888/15625)⟩⟩, ⟨.polynomial 39, [52, 98, 11], ⟨235, true, (73411/200000)⟩⟩, ⟨.polynomial 86, [99, 10, 9], ⟨258, true, (40831/100000)⟩⟩, ⟨.polynomial 40, [99, 16, 86], ⟨259, true, (169061/500000)⟩⟩, ⟨.polynomial 87, [93, 91, 20], ⟨145, true, (279411/1000000)⟩⟩, ⟨.polynomial 46, [21, 89, 46], ⟨156, true, (6387/20000)⟩⟩, ⟨.polynomial 49, [29, 6], ⟨59, true, (63087/500000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (720589/1000000)⟩⟩]
def state16 : List Endpoint := [⟨134, false, (720589/1000000)⟩, ⟨59, true, (63087/500000)⟩, ⟨156, true, (6387/20000)⟩, ⟨145, true, (279411/1000000)⟩, ⟨259, true, (169061/500000)⟩, ⟨258, true, (40831/100000)⟩, ⟨235, true, (73411/200000)⟩, ⟨18, true, (4888/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [23], ⟨135, false, (5467/6250)⟩⟩, ⟨.polynomial 53, [46], ⟨345, false, (59631/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [90, 106, 112, 58, 32, 86], ⟨78, false, (124921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 107, 113, 59, 51, 9], ⟨357, true, (144069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [92, 108, 114, 60, 51, 9], ⟨578, true, (151931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 23, 47, 34, 114, 40, 98], ⟨169, true, (92811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [93, 2, 116, 16, 34, 51], ⟨157, true, (23413/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [70, 57, 62, 36, 54, 34, 2], ⟨568, true, (237283/1000000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (237283/1000000)⟩, ⟨157, true, (23413/250000)⟩, ⟨169, true, (92811/500000)⟩, ⟨578, true, (151931/1000000)⟩, ⟨357, true, (144069/1000000)⟩, ⟨78, false, (124921/200000)⟩, ⟨345, false, (59631/200000)⟩, ⟨135, false, (5467/6250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨568, true, (237283/1000000)⟩, ⟨157, true, (23413/250000)⟩, ⟨169, true, (92811/500000)⟩, ⟨357, true, (144069/1000000)⟩, ⟨78, false, (124921/200000)⟩, ⟨345, false, (59631/200000)⟩, ⟨135, false, (5467/6250)⟩, ⟨134, false, (720589/1000000)⟩, ⟨59, true, (63087/500000)⟩, ⟨156, true, (6387/20000)⟩, ⟨145, true, (279411/1000000)⟩, ⟨259, true, (169061/500000)⟩, ⟨18, true, (4888/15625)⟩, ⟨56, false, (288089/500000)⟩, ⟨45, true, (159493/500000)⟩, ⟨379, true, (16411/125000)⟩, ⟨689, true, (185353/1000000)⟩, ⟨146, true, (32817/200000)⟩, ⟨47, true, (66493/500000)⟩, ⟨268, true, (107993/1000000)⟩, ⟨126, true, (62831/500000)⟩, ⟨356, true, (153423/1000000)⟩, ⟨69, true, (2947/15625)⟩, ⟨38, true, (51009/500000)⟩, ⟨16, true, (7927/62500)⟩, ⟨345, true, (783/6250)⟩, ⟨358, true, (70851/500000)⟩, ⟨36, true, (21927/200000)⟩, ⟨489, true, (63419/200000)⟩, ⟨149, true, (30441/100000)⟩, ⟨139, true, (21813/62500)⟩, ⟨138, true, (59747/200000)⟩, ⟨247, true, (305771/1000000)⟩, ⟨237, true, (315627/1000000)⟩, ⟨56, true, (317111/1000000)⟩, ⟨48, true, (5067/15625)⟩, ⟨25, true, (17849/50000)⟩, ⟨135, true, (140369/200000)⟩, ⟨249, true, (351363/500000)⟩, ⟨58, true, (359461/500000)⟩, ⟨167, true, (132939/1000000)⟩, ⟨137, true, (68117/200000)⟩, ⟨378, true, (137409/1000000)⟩, ⟨78, true, (351951/1000000)⟩, ⟨67, true, (131111/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (165691852035039/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (170863706035039/251000000000000)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 35, 37, 41, 42, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 57, 59, 61, 62, 63, 71, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [61, 73, 22, 27, 35, 75, 28], ⟨468, true, (148541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [62, 74, 23, 28, 44, 43, 65], ⟨678, true, (33031/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 74, 86, 20, 85, 31, 70], ⟨179, true, (60941/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [16, 70, 47, 87, 38, 74, 2], ⟨478, true, (4353/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [17, 71, 48, 88, 43, 4], ⟨578, true, (154339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [64, 5, 87, 39, 64], ⟨56, false, (136553/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [64, 71, 88, 30, 20, 16, 77], ⟨456, true, (71967/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 89, 51, 94, 40, 88], ⟨236, true, (126147/1000000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (126147/1000000)⟩, ⟨456, true, (71967/500000)⟩, ⟨56, false, (136553/250000)⟩, ⟨578, true, (154339/1000000)⟩, ⟨478, true, (4353/31250)⟩, ⟨179, true, (60941/500000)⟩, ⟨678, true, (33031/250000)⟩, ⟨468, true, (148541/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 1, 87, 88, 46, 19], ⟨269, true, (36659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 26, 29, 89, 90, 84, 40], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [63, 75, 29, 30, 42, 80, 6], ⟨467, true, (15573/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 76, 30, 31, 49, 40, 39], ⟨469, true, (352069/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 28, 3, 31, 98, 24, 95], ⟨16, true, (129777/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 14, 54, 16, 100, 49, 99], ⟨27, true, (24473/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [65, 79, 4, 88, 29, 11, 78], ⟨679, true, (105479/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [65, 17, 88, 89, 21, 83], ⟨156, false, (78299/125000)⟩⟩]
def state19 : List Endpoint := [⟨156, false, (78299/125000)⟩, ⟨679, true, (105479/1000000)⟩, ⟨27, true, (24473/125000)⟩, ⟨16, true, (129777/1000000)⟩, ⟨469, true, (352069/1000000)⟩, ⟨467, true, (15573/125000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (36659/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 17, 86, 88, 101, 50, 3], ⟨67, true, (136663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 18, 87, 89, 52, 56, 29], ⟨78, true, (47841/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 58, 85, 19, 44, 49, 8], ⟨378, true, (36959/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 83, 85, 14, 56, 50, 49], ⟨137, true, (182149/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 84, 86, 15, 41, 10, 93], ⟨367, true, (104083/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [67, 85, 87, 16, 30, 86, 23], ⟨167, true, (72107/500000)⟩⟩, ⟨.polynomial 54, [1, 89], ⟨35, true, (703933/1000000)⟩⟩, ⟨.polynomial 55, [90, 21], ⟨58, true, (365987/500000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (365987/500000)⟩, ⟨35, true, (703933/1000000)⟩, ⟨167, true, (72107/500000)⟩, ⟨367, true, (104083/1000000)⟩, ⟨137, true, (182149/500000)⟩, ⟨378, true, (36959/250000)⟩, ⟨78, true, (47841/125000)⟩, ⟨67, true, (136663/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨58, true, (365987/500000)⟩, ⟨35, true, (703933/1000000)⟩, ⟨167, true, (72107/500000)⟩, ⟨367, true, (104083/1000000)⟩, ⟨137, true, (182149/500000)⟩, ⟨378, true, (36959/250000)⟩, ⟨78, true, (47841/125000)⟩, ⟨67, true, (136663/1000000)⟩, ⟨679, true, (105479/1000000)⟩, ⟨27, true, (24473/125000)⟩, ⟨16, true, (129777/1000000)⟩, ⟨469, true, (352069/1000000)⟩, ⟨467, true, (15573/125000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (126147/1000000)⟩, ⟨56, false, (136553/250000)⟩, ⟨478, true, (4353/31250)⟩, ⟨179, true, (60941/500000)⟩, ⟨468, true, (148541/1000000)⟩, ⟨568, true, (237283/1000000)⟩, ⟨157, true, (23413/250000)⟩, ⟨169, true, (92811/500000)⟩, ⟨357, true, (144069/1000000)⟩, ⟨78, false, (124921/200000)⟩, ⟨345, false, (59631/200000)⟩, ⟨135, false, (5467/6250)⟩, ⟨134, false, (720589/1000000)⟩, ⟨59, true, (63087/500000)⟩, ⟨45, true, (159493/500000)⟩, ⟨379, true, (16411/125000)⟩, ⟨356, true, (153423/1000000)⟩, ⟨38, true, (51009/500000)⟩, ⟨345, true, (783/6250)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 39, 45, 47, 49, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [60, 8], ⟨249, true, (705329/1000000)⟩⟩, ⟨.polynomial 57, [4, 51], ⟨135, true, (703933/1000000)⟩⟩, ⟨.polynomial 0, [11, 69, 63], ⟨25, true, (47723/125000)⟩⟩, ⟨.polynomial 58, [71, 68, 21], ⟨48, true, (334541/1000000)⟩⟩, ⟨.polynomial 59, [71, 11, 54], ⟨56, true, (322663/1000000)⟩⟩, ⟨.polynomial 60, [48, 0, 70], ⟨568, false, (14401/31250)⟩⟩, ⟨.polynomial 61, [16, 71, 54], ⟨18, true, (315777/1000000)⟩⟩, ⟨.polynomial 62, [21, 69, 37], ⟨235, true, (37257/100000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (37257/100000)⟩, ⟨18, true, (315777/1000000)⟩, ⟨568, false, (14401/31250)⟩, ⟨56, true, (322663/1000000)⟩, ⟨48, true, (334541/1000000)⟩, ⟨25, true, (47723/125000)⟩, ⟨135, true, (703933/1000000)⟩, ⟨249, true, (705329/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [22, 68, 11], ⟨237, true, (32323/100000)⟩⟩, ⟨.polynomial 64, [72, 69, 21], ⟨247, true, (38823/125000)⟩⟩, ⟨.polynomial 65, [32, 39, 59], ⟨359, true, (368357/1000000)⟩⟩, ⟨.polynomial 66, [68, 24, 59], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 67, [69, 68, 33], ⟨139, true, (185811/500000)⟩⟩, ⟨.polynomial 88, [68, 66, 33], ⟨145, true, (69913/250000)⟩⟩, ⟨.polynomial 68, [67, 66, 31], ⟨149, true, (153941/500000)⟩⟩, ⟨.polynomial 69, [31, 67, 62], ⟨489, true, (20331/62500)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (20331/62500)⟩, ⟨149, true, (153941/500000)⟩, ⟨145, true, (69913/250000)⟩, ⟨139, true, (185811/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (368357/1000000)⟩, ⟨247, true, (38823/125000)⟩, ⟨237, true, (32323/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [36, 66, 18], ⟨156, true, (165433/500000)⟩⟩, ⟨.polynomial 71, [67, 66, 25], ⟨569, true, (291479/1000000)⟩⟩, ⟨.polynomial 3, [88, 18, 15, 49, 63], ⟨28, true, (61051/500000)⟩⟩, ⟨.polynomial 4, [20, 84, 50, 14, 62], ⟨36, true, (56123/500000)⟩⟩, ⟨.polynomial 5, [20, 86, 47, 13, 62], ⟨15, true, (61561/500000)⟩⟩, ⟨.polynomial 9, [53, 9, 79, 19, 47], ⟨358, true, (143151/1000000)⟩⟩, ⟨.polynomial 72, [81, 76, 80, 8, 46], ⟨148, true, (225823/1000000)⟩⟩, ⟨.polynomial 12, [24, 84, 90, 15, 69], ⟨357, true, (145093/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (145093/1000000)⟩, ⟨148, true, (225823/1000000)⟩, ⟨358, true, (143151/1000000)⟩, ⟨15, true, (61561/500000)⟩, ⟨36, true, (56123/500000)⟩, ⟨28, true, (61051/500000)⟩, ⟨569, true, (291479/1000000)⟩, ⟨156, true, (165433/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [25, 78, 52, 2, 67], ⟨345, true, (31697/250000)⟩⟩, ⟨.polynomial 73, [4, 1, 92, 23, 70], ⟨157, true, (95071/1000000)⟩⟩, ⟨.polynomial 90, [27, 76, 93, 56, 41], ⟨357, true, (18247/125000)⟩⟩, ⟨.polynomial 91, [94, 46, 27, 77, 42], ⟨578, true, (165029/1000000)⟩⟩, ⟨.polynomial 75, [23, 76, 93, 11, 22], ⟨16, true, (131887/1000000)⟩⟩, ⟨.polynomial 77, [10, 7, 29, 93, 69], ⟨38, true, (26201/250000)⟩⟩, ⟨.polynomial 78, [81, 10, 17, 25, 19, 1, 55], ⟨69, true, (40911/200000)⟩⟩, ⟨.polynomial 79, [81, 1, 34, 31, 4, 96, 54], ⟨356, true, (79657/500000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (79657/500000)⟩, ⟨69, true, (40911/200000)⟩, ⟨38, true, (26201/250000)⟩, ⟨16, true, (131887/1000000)⟩, ⟨578, true, (165029/1000000)⟩, ⟨357, true, (18247/125000)⟩, ⟨157, true, (95071/1000000)⟩, ⟨345, true, (31697/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [11, 48, 25, 87, 32, 85, 67], ⟨47, true, (8561/62500)⟩⟩, ⟨.polynomial 92, [103, 16, 25, 4, 30, 90, 78], ⟨126, true, (32919/250000)⟩⟩, ⟨.polynomial 28, [62, 82, 88, 5, 30, 17, 77], ⟨146, true, (43531/250000)⟩⟩, ⟨.polynomial 93, [105, 54, 27, 100, 32, 48, 80], ⟨268, true, (4589/40000)⟩⟩, ⟨.polynomial 83, [13, 92, 24, 47, 94, 57, 62], ⟨689, true, (100041/500000)⟩⟩, ⟨.polynomial 31, [35, 84, 25, 86, 15, 54, 72], ⟨379, true, (132553/1000000)⟩⟩, ⟨.polynomial 84, [18, 45, 41], ⟨37, true, (11031/31250)⟩⟩, ⟨.polynomial 34, [6, 106, 94], ⟨45, true, (10093/31250)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (10093/31250)⟩, ⟨37, true, (11031/31250)⟩, ⟨379, true, (132553/1000000)⟩, ⟨689, true, (100041/500000)⟩, ⟨268, true, (4589/40000)⟩, ⟨146, true, (43531/250000)⟩, ⟨126, true, (32919/250000)⟩, ⟨47, true, (8561/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (10093/31250)⟩, ⟨37, true, (11031/31250)⟩, ⟨379, true, (132553/1000000)⟩, ⟨689, true, (100041/500000)⟩, ⟨268, true, (4589/40000)⟩, ⟨146, true, (43531/250000)⟩, ⟨126, true, (32919/250000)⟩, ⟨356, true, (79657/500000)⟩, ⟨69, true, (40911/200000)⟩, ⟨38, true, (26201/250000)⟩, ⟨16, true, (131887/1000000)⟩, ⟨578, true, (165029/1000000)⟩, ⟨357, true, (18247/125000)⟩, ⟨157, true, (95071/1000000)⟩, ⟨345, true, (31697/250000)⟩, ⟨358, true, (143151/1000000)⟩, ⟨15, true, (61561/500000)⟩, ⟨36, true, (56123/500000)⟩, ⟨569, true, (291479/1000000)⟩, ⟨489, true, (20331/62500)⟩, ⟨149, true, (153941/500000)⟩, ⟨139, true, (185811/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨247, true, (38823/125000)⟩, ⟨237, true, (32323/100000)⟩, ⟨56, true, (322663/1000000)⟩, ⟨48, true, (334541/1000000)⟩, ⟨25, true, (47723/125000)⟩, ⟨135, true, (703933/1000000)⟩, ⟨249, true, (705329/1000000)⟩, ⟨58, true, (365987/500000)⟩, ⟨35, true, (703933/1000000)⟩, ⟨167, true, (72107/500000)⟩, ⟨367, true, (104083/1000000)⟩, ⟨137, true, (182149/500000)⟩, ⟨378, true, (36959/250000)⟩, ⟨78, true, (47841/125000)⟩, ⟨67, true, (136663/1000000)⟩, ⟨56, false, (136553/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [10, 70, 53], ⟨18, true, (317887/1000000)⟩⟩, ⟨.polynomial 94, [71, 9, 4], ⟨89, true, (497637/1000000)⟩⟩, ⟨.polynomial 87, [62, 60, 15], ⟨145, true, (281071/1000000)⟩⟩, ⟨.polynomial 46, [16, 58, 35], ⟨156, true, (66457/200000)⟩⟩, ⟨.polynomial 49, [22, 42], ⟨59, true, (135849/1000000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (718929/1000000)⟩⟩, ⟨.polynomial 53, [20], ⟨135, false, (218303/250000)⟩⟩, ⟨.polynomial 53, [35], ⟨345, false, (296067/1000000)⟩⟩]
def state26 : List Endpoint := [⟨345, false, (296067/1000000)⟩, ⟨135, false, (218303/250000)⟩, ⟨134, false, (718929/1000000)⟩, ⟨59, true, (135849/1000000)⟩, ⟨156, true, (66457/200000)⟩, ⟨145, true, (281071/1000000)⟩, ⟨89, true, (497637/1000000)⟩, ⟨18, true, (317887/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 15, 33, 25, 79, 29, 64], ⟨169, true, (12223/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 21, 81, 10, 25, 37], ⟨157, true, (19039/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 22, 82, 11, 81, 31, 66], ⟨179, true, (122563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 44, 48, 28, 41, 26, 22], ⟨568, true, (244701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [62, 73, 20, 29, 38, 75, 31], ⟨468, true, (75753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [63, 74, 21, 30, 49, 48, 65], ⟨678, true, (138999/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 69, 51, 86, 45, 21], ⟨357, true, (146979/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 70, 52, 87, 41, 74, 2], ⟨478, true, (144087/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (144087/1000000)⟩, ⟨357, true, (146979/1000000)⟩, ⟨678, true, (138999/1000000)⟩, ⟨468, true, (75753/500000)⟩, ⟨568, true, (244701/1000000)⟩, ⟨179, true, (122563/1000000)⟩, ⟨157, true, (19039/200000)⟩, ⟨169, true, (12223/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 71, 53, 88, 46, 4], ⟨578, true, (41573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 5, 87, 42, 66], ⟨56, false, (269397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [67, 1, 54, 90, 67], ⟨78, false, (617203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 89, 56, 94, 43, 88], ⟨236, true, (127691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 25, 26, 88, 89, 83, 42], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 74, 25, 27, 44, 79, 5], ⟨467, true, (126257/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 75, 26, 28, 51, 42, 41], ⟨469, true, (356303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 19, 85, 30, 16], ⟨156, false, (310449/500000)⟩⟩]
def state28 : List Endpoint := [⟨156, false, (310449/500000)⟩, ⟨469, true, (356303/1000000)⟩, ⟨467, true, (126257/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127691/1000000)⟩, ⟨78, false, (617203/1000000)⟩, ⟨56, false, (269397/500000)⟩, ⟨578, true, (41573/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 14, 58, 9, 99, 51, 98], ⟨27, true, (106739/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [69, 78, 4, 87, 27, 14, 77], ⟨679, true, (52923/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 16, 84, 86, 99, 51, 36], ⟨67, true, (68973/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 17, 85, 87, 53, 57, 26], ⟨78, true, (97511/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 60, 83, 18, 43, 50, 7], ⟨378, true, (37351/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 81, 83, 12, 57, 51, 50], ⟨137, true, (186103/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 82, 84, 13, 37, 9, 91], ⟨367, true, (104907/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [71, 83, 85, 14, 27, 84, 22], ⟨167, true, (74979/500000)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (74979/500000)⟩, ⟨367, true, (104907/1000000)⟩, ⟨137, true, (186103/500000)⟩, ⟨378, true, (37351/250000)⟩, ⟨78, true, (97511/250000)⟩, ⟨67, true, (68973/500000)⟩, ⟨679, true, (52923/500000)⟩, ⟨27, true, (106739/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨167, true, (74979/500000)⟩, ⟨367, true, (104907/1000000)⟩, ⟨137, true, (186103/500000)⟩, ⟨378, true, (37351/250000)⟩, ⟨78, true, (97511/250000)⟩, ⟨67, true, (68973/500000)⟩, ⟨679, true, (52923/500000)⟩, ⟨27, true, (106739/500000)⟩, ⟨469, true, (356303/1000000)⟩, ⟨467, true, (126257/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127691/1000000)⟩, ⟨78, false, (617203/1000000)⟩, ⟨56, false, (269397/500000)⟩, ⟨478, true, (144087/1000000)⟩, ⟨357, true, (146979/1000000)⟩, ⟨678, true, (138999/1000000)⟩, ⟨468, true, (75753/500000)⟩, ⟨568, true, (244701/1000000)⟩, ⟨179, true, (122563/1000000)⟩, ⟨157, true, (19039/200000)⟩, ⟨169, true, (12223/62500)⟩, ⟨345, false, (296067/1000000)⟩, ⟨135, false, (218303/250000)⟩, ⟨134, false, (718929/1000000)⟩, ⟨59, true, (135849/1000000)⟩, ⟨89, true, (497637/1000000)⟩, ⟨18, true, (317887/1000000)⟩, ⟨45, true, (10093/31250)⟩, ⟨379, true, (132553/1000000)⟩, ⟨356, true, (79657/500000)⟩, ⟨38, true, (26201/250000)⟩, ⟨345, true, (31697/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6970447/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 39, 41, 46, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [1, 49], ⟨35, true, (704757/1000000)⟩⟩, ⟨.polynomial 55, [50, 17], ⟨58, true, (738849/1000000)⟩⟩, ⟨.polynomial 56, [61, 8], ⟨249, true, (22053/31250)⟩⟩, ⟨.polynomial 57, [4, 52], ⟨135, true, (704757/1000000)⟩⟩, ⟨.polynomial 0, [11, 70, 64], ⟨25, true, (199739/500000)⟩⟩, ⟨.polynomial 58, [72, 69, 22], ⟨48, true, (168753/500000)⟩⟩, ⟨.polynomial 59, [72, 11, 55], ⟨56, true, (161973/500000)⟩⟩, ⟨.polynomial 60, [50, 0, 71], ⟨568, false, (459549/1000000)⟩⟩]
def state30 : List Endpoint := [⟨568, false, (459549/1000000)⟩, ⟨56, true, (161973/500000)⟩, ⟨48, true, (168753/500000)⟩, ⟨25, true, (199739/500000)⟩, ⟨135, true, (704757/1000000)⟩, ⟨249, true, (22053/31250)⟩, ⟨58, true, (738849/1000000)⟩, ⟨35, true, (704757/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [19, 69, 38], ⟨235, true, (76001/200000)⟩⟩, ⟨.polynomial 63, [20, 68, 10], ⟨237, true, (162799/500000)⟩⟩, ⟨.polynomial 64, [72, 69, 19], ⟨247, true, (312257/1000000)⟩⟩, ⟨.polynomial 65, [26, 40, 59], ⟨359, true, (93133/250000)⟩⟩, ⟨.polynomial 66, [68, 22, 59], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 67, [69, 68, 34], ⟨139, true, (5962/15625)⟩⟩, ⟨.polynomial 88, [68, 66, 34], ⟨145, true, (56239/200000)⟩⟩, ⟨.polynomial 68, [67, 66, 34], ⟨149, true, (308563/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (308563/1000000)⟩, ⟨145, true, (56239/200000)⟩, ⟨139, true, (5962/15625)⟩, ⟨138, true, (301051/1000000)⟩, ⟨359, true, (93133/250000)⟩, ⟨247, true, (312257/1000000)⟩, ⟨237, true, (162799/500000)⟩, ⟨235, true, (76001/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 69, [30, 67, 62], ⟨489, true, (330087/1000000)⟩⟩, ⟨.polynomial 70, [37, 66, 17], ⟨156, true, (338153/1000000)⟩⟩, ⟨.polynomial 71, [67, 66, 24], ⟨569, true, (145923/500000)⟩⟩, ⟨.polynomial 3, [88, 17, 14, 50, 64], ⟨28, true, (126161/1000000)⟩⟩, ⟨.polynomial 4, [19, 84, 51, 13, 63], ⟨36, true, (14189/125000)⟩⟩, ⟨.polynomial 5, [19, 86, 46, 48, 63], ⟨15, true, (7979/62500)⟩⟩, ⟨.polynomial 9, [54, 9, 79, 18, 46], ⟨358, true, (144259/1000000)⟩⟩, ⟨.polynomial 72, [81, 76, 80, 8, 45], ⟨148, true, (2279/10000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (2279/10000)⟩, ⟨358, true, (144259/1000000)⟩, ⟨15, true, (7979/62500)⟩, ⟨36, true, (14189/125000)⟩, ⟨28, true, (126161/1000000)⟩, ⟨569, true, (145923/500000)⟩, ⟨156, true, (338153/1000000)⟩, ⟨489, true, (330087/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [23, 77, 52, 1, 67], ⟨345, true, (25587/200000)⟩⟩, ⟨.polynomial 73, [3, 40, 91, 21, 70], ⟨157, true, (19237/200000)⟩⟩, ⟨.polynomial 90, [25, 75, 92, 56, 39], ⟨357, true, (29829/200000)⟩⟩, ⟨.polynomial 91, [93, 45, 25, 76, 40], ⟨578, true, (21221/125000)⟩⟩, ⟨.polynomial 75, [21, 75, 92, 10, 20], ⟨16, true, (13399/100000)⟩⟩, ⟨.polynomial 77, [9, 6, 27, 92, 69], ⟨38, true, (10647/100000)⟩⟩, ⟨.polynomial 78, [80, 9, 16, 23, 18, 1, 53], ⟨69, true, (210807/1000000)⟩⟩, ⟨.polynomial 79, [80, 1, 32, 29, 4, 95, 43], ⟨356, true, (164099/1000000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (164099/1000000)⟩, ⟨69, true, (210807/1000000)⟩, ⟨38, true, (10647/100000)⟩, ⟨16, true, (13399/100000)⟩, ⟨578, true, (21221/125000)⟩, ⟨357, true, (29829/200000)⟩, ⟨157, true, (19237/200000)⟩, ⟨345, true, (25587/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [10, 46, 59, 86, 30, 84, 67], ⟨47, true, (139463/1000000)⟩⟩, ⟨.polynomial 92, [102, 15, 24, 4, 28, 89, 78], ⟨126, true, (136357/1000000)⟩⟩, ⟨.polynomial 28, [62, 81, 87, 5, 28, 16, 77], ⟨146, true, (22337/125000)⟩⟩, ⟨.polynomial 93, [104, 53, 26, 99, 30, 45, 80], ⟨268, true, (371/3125)⟩⟩, ⟨.polynomial 83, [12, 91, 23, 44, 93, 57, 60], ⟨689, true, (203981/1000000)⟩⟩, ⟨.polynomial 31, [33, 83, 24, 85, 14, 56, 72], ⟨379, true, (33237/250000)⟩⟩, ⟨.polynomial 32, [31, 84, 87, 64, 104, 1, 72], ⟨67, true, (138199/1000000)⟩⟩, ⟨.polynomial 84, [18, 0, 40], ⟨37, true, (178309/500000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (178309/500000)⟩, ⟨67, true, (138199/1000000)⟩, ⟨379, true, (33237/250000)⟩, ⟨689, true, (203981/1000000)⟩, ⟨268, true, (371/3125)⟩, ⟨146, true, (22337/125000)⟩, ⟨126, true, (136357/1000000)⟩, ⟨47, true, (139463/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨37, true, (178309/500000)⟩, ⟨67, true, (138199/1000000)⟩, ⟨379, true, (33237/250000)⟩, ⟨689, true, (203981/1000000)⟩, ⟨268, true, (371/3125)⟩, ⟨146, true, (22337/125000)⟩, ⟨126, true, (136357/1000000)⟩, ⟨47, true, (139463/1000000)⟩, ⟨356, true, (164099/1000000)⟩, ⟨69, true, (210807/1000000)⟩, ⟨38, true, (10647/100000)⟩, ⟨16, true, (13399/100000)⟩, ⟨578, true, (21221/125000)⟩, ⟨357, true, (29829/200000)⟩, ⟨157, true, (19237/200000)⟩, ⟨345, true, (25587/200000)⟩, ⟨358, true, (144259/1000000)⟩, ⟨15, true, (7979/62500)⟩, ⟨36, true, (14189/125000)⟩, ⟨569, true, (145923/500000)⟩, ⟨489, true, (330087/1000000)⟩, ⟨149, true, (308563/1000000)⟩, ⟨139, true, (5962/15625)⟩, ⟨138, true, (301051/1000000)⟩, ⟨247, true, (312257/1000000)⟩, ⟨237, true, (162799/500000)⟩, ⟨48, true, (168753/500000)⟩, ⟨25, true, (199739/500000)⟩, ⟨135, true, (704757/1000000)⟩, ⟨249, true, (22053/31250)⟩, ⟨58, true, (738849/1000000)⟩, ⟨35, true, (704757/1000000)⟩, ⟨167, true, (74979/500000)⟩, ⟨367, true, (104907/1000000)⟩, ⟨137, true, (186103/500000)⟩, ⟨378, true, (37351/250000)⟩, ⟨78, true, (97511/250000)⟩, ⟨56, false, (269397/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 29, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [7, 70, 59], ⟨45, true, (325463/1000000)⟩⟩, ⟨.polynomial 35, [71, 2, 55], ⟨56, true, (324199/1000000)⟩⟩, ⟨.polynomial 37, [13, 70, 54], ⟨18, true, (31999/100000)⟩⟩, ⟨.polynomial 94, [71, 12, 6], ⟨89, true, (126947/250000)⟩⟩, ⟨.polynomial 87, [63, 61, 18], ⟨145, true, (56437/200000)⟩⟩, ⟨.polynomial 46, [19, 59, 37], ⟨156, true, (339143/1000000)⟩⟩, ⟨.polynomial 49, [25, 43], ⟨59, true, (17267/125000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (143563/200000)⟩⟩]
def state35 : List Endpoint := [⟨134, false, (143563/200000)⟩, ⟨59, true, (17267/125000)⟩, ⟨156, true, (339143/1000000)⟩, ⟨145, true, (56437/200000)⟩, ⟨89, true, (126947/250000)⟩, ⟨18, true, (31999/100000)⟩, ⟨56, true, (324199/1000000)⟩, ⟨45, true, (325463/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [23], ⟨135, false, (174413/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 17, 7, 27, 78, 31, 64], ⟨169, true, (39947/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 23, 80, 10, 27, 38], ⟨157, true, (96501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 24, 81, 11, 80, 33, 66], ⟨179, true, (61809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 45, 13, 30, 42, 28, 24], ⟨568, true, (248247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [62, 73, 22, 31, 39, 75, 33], ⟨468, true, (9553/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [63, 74, 23, 32, 50, 49, 65], ⟨678, true, (140631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 69, 16, 85, 46, 23], ⟨357, true, (149971/1000000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (149971/1000000)⟩, ⟨678, true, (140631/1000000)⟩, ⟨468, true, (9553/62500)⟩, ⟨568, true, (248247/1000000)⟩, ⟨179, true, (61809/500000)⟩, ⟨157, true, (96501/1000000)⟩, ⟨169, true, (39947/200000)⟩, ⟨135, false, (174413/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 70, 17, 86, 42, 74, 2], ⟨478, true, (145533/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 71, 18, 87, 47, 4], ⟨578, true, (8519/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 5, 86, 16, 66], ⟨56, false, (33453/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [67, 1, 55, 89, 67], ⟨78, false, (122623/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 88, 21, 93, 45, 87], ⟨236, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 26, 27, 87, 88, 83, 44], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 74, 26, 28, 46, 79, 5], ⟨467, true, (31747/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 75, 27, 29, 52, 44, 43], ⟨469, true, (17887/50000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (17887/50000)⟩, ⟨467, true, (31747/250000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (128281/1000000)⟩, ⟨78, false, (122623/200000)⟩, ⟨56, false, (33453/62500)⟩, ⟨578, true, (8519/50000)⟩, ⟨478, true, (145533/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 18, 85, 32, 15], ⟨156, false, (307483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 14, 59, 9, 98, 52, 97], ⟨27, true, (223807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [69, 78, 4, 87, 28, 14, 77], ⟨679, true, (53067/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 16, 84, 86, 98, 25, 38], ⟨67, true, (27711/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 17, 85, 87, 54, 58, 25], ⟨78, true, (196567/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 61, 83, 18, 45, 52, 7], ⟨378, true, (37579/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 81, 83, 12, 58, 53, 52], ⟨137, true, (375329/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 82, 84, 13, 39, 9, 91], ⟨367, true, (21111/200000)⟩⟩]
def state38 : List Endpoint := [⟨367, true, (21111/200000)⟩, ⟨137, true, (375329/1000000)⟩, ⟨378, true, (37579/250000)⟩, ⟨78, true, (196567/500000)⟩, ⟨67, true, (27711/200000)⟩, ⟨679, true, (53067/500000)⟩, ⟨27, true, (223807/1000000)⟩, ⟨156, false, (307483/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨367, true, (21111/200000)⟩, ⟨137, true, (375329/1000000)⟩, ⟨378, true, (37579/250000)⟩, ⟨78, true, (196567/500000)⟩, ⟨67, true, (27711/200000)⟩, ⟨679, true, (53067/500000)⟩, ⟨27, true, (223807/1000000)⟩, ⟨469, true, (17887/50000)⟩, ⟨467, true, (31747/250000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (128281/1000000)⟩, ⟨78, false, (122623/200000)⟩, ⟨56, false, (33453/62500)⟩, ⟨578, true, (8519/50000)⟩, ⟨478, true, (145533/1000000)⟩, ⟨357, true, (149971/1000000)⟩, ⟨678, true, (140631/1000000)⟩, ⟨468, true, (9553/62500)⟩, ⟨568, true, (248247/1000000)⟩, ⟨179, true, (61809/500000)⟩, ⟨157, true, (96501/1000000)⟩, ⟨169, true, (39947/200000)⟩, ⟨135, false, (174413/200000)⟩, ⟨134, false, (143563/200000)⟩, ⟨59, true, (17267/125000)⟩, ⟨156, true, (339143/1000000)⟩, ⟨89, true, (126947/250000)⟩, ⟨18, true, (31999/100000)⟩, ⟨45, true, (325463/1000000)⟩, ⟨379, true, (33237/250000)⟩, ⟨356, true, (164099/1000000)⟩, ⟨38, true, (10647/100000)⟩, ⟨345, true, (25587/200000)⟩, ⟨489, true, (330087/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 40, 42, 47, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [35, 47, 49, 13, 25, 48, 21], ⟨167, true, (152519/1000000)⟩⟩, ⟨.polynomial 95, [34, 38], ⟨148, true, (46221/200000)⟩⟩, ⟨.polynomial 54, [2, 52], ⟨35, true, (141081/200000)⟩⟩, ⟨.polynomial 55, [53, 19], ⟨58, true, (740481/1000000)⟩⟩, ⟨.polynomial 56, [63, 9], ⟨249, true, (11031/15625)⟩⟩, ⟨.polynomial 57, [5, 55], ⟨135, true, (141081/200000)⟩⟩, ⟨.polynomial 0, [12, 72, 66], ⟨25, true, (409807/1000000)⟩⟩, ⟨.polynomial 58, [74, 71, 24], ⟨48, true, (10589/31250)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (10589/31250)⟩, ⟨25, true, (409807/1000000)⟩, ⟨135, true, (141081/200000)⟩, ⟨249, true, (11031/15625)⟩, ⟨58, true, (740481/1000000)⟩, ⟨35, true, (141081/200000)⟩, ⟨148, true, (46221/200000)⟩, ⟨167, true, (152519/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [74, 12, 58], ⟨56, true, (64911/200000)⟩⟩, ⟨.polynomial 60, [53, 0, 73], ⟨568, false, (22947/50000)⟩⟩, ⟨.polynomial 62, [20, 71, 40], ⟨235, true, (19269/50000)⟩⟩, ⟨.polynomial 63, [21, 70, 11], ⟨237, true, (81709/250000)⟩⟩, ⟨.polynomial 64, [74, 71, 20], ⟨247, true, (78247/250000)⟩⟩, ⟨.polynomial 65, [28, 42, 62], ⟨359, true, (375919/1000000)⟩⟩, ⟨.polynomial 66, [71, 23, 62], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 67, [72, 71, 36], ⟨139, true, (77147/200000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (77147/200000)⟩, ⟨138, true, (12043/40000)⟩, ⟨359, true, (375919/1000000)⟩, ⟨247, true, (78247/250000)⟩, ⟨237, true, (81709/250000)⟩, ⟨235, true, (19269/50000)⟩, ⟨568, false, (22947/50000)⟩, ⟨56, true, (64911/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [69, 68, 35], ⟨149, true, (154809/500000)⟩⟩, ⟨.polynomial 69, [31, 69, 64], ⟨489, true, (331533/1000000)⟩⟩, ⟨.polynomial 70, [38, 68, 17], ⟨156, true, (17101/50000)⟩⟩, ⟨.polynomial 71, [69, 68, 24], ⟨569, true, (146067/500000)⟩⟩, ⟨.polynomial 3, [89, 16, 13, 51, 66], ⟨28, true, (32087/250000)⟩⟩, ⟨.polynomial 5, [17, 86, 45, 48, 64], ⟨15, true, (128999/1000000)⟩⟩, ⟨.polynomial 9, [54, 7, 80, 16, 45], ⟨358, true, (36263/250000)⟩⟩, ⟨.polynomial 89, [20, 77, 51, 0, 67], ⟨345, true, (128707/1000000)⟩⟩]
def state41 : List Endpoint := [⟨345, true, (128707/1000000)⟩, ⟨358, true, (36263/250000)⟩, ⟨15, true, (128999/1000000)⟩, ⟨28, true, (32087/250000)⟩, ⟨569, true, (146067/500000)⟩, ⟨156, true, (17101/50000)⟩, ⟨489, true, (331533/1000000)⟩, ⟨149, true, (154809/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 73, [2, 39, 90, 18, 70], ⟨157, true, (48459/500000)⟩⟩, ⟨.polynomial 90, [22, 75, 91, 55, 37], ⟨357, true, (151077/1000000)⟩⟩, ⟨.polynomial 91, [92, 44, 22, 76, 38], ⟨578, true, (10737/62500)⟩⟩, ⟨.polynomial 96, [18, 36, 91, 57, 17], ⟨36, true, (14329/125000)⟩⟩, ⟨.polynomial 75, [19, 76, 92, 9, 18], ⟨16, true, (5403/40000)⟩⟩, ⟨.polynomial 77, [8, 6, 25, 92, 70], ⟨38, true, (107167/1000000)⟩⟩, ⟨.polynomial 78, [81, 2, 14, 21, 16, 1, 52], ⟨69, true, (214009/1000000)⟩⟩, ⟨.polynomial 79, [81, 1, 31, 27, 5, 95, 42], ⟨356, true, (83327/500000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (83327/500000)⟩, ⟨69, true, (214009/1000000)⟩, ⟨38, true, (107167/1000000)⟩, ⟨16, true, (5403/40000)⟩, ⟨36, true, (14329/125000)⟩, ⟨578, true, (10737/62500)⟩, ⟨357, true, (151077/1000000)⟩, ⟨157, true, (48459/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [10, 46, 59, 87, 28, 85, 68], ⟨47, true, (140331/1000000)⟩⟩, ⟨.polynomial 92, [102, 14, 22, 4, 26, 90, 79], ⟨126, true, (69581/500000)⟩⟩, ⟨.polynomial 28, [62, 82, 88, 5, 26, 15, 78], ⟨146, true, (5659/31250)⟩⟩, ⟨.polynomial 93, [104, 53, 24, 99, 28, 44, 81], ⟨268, true, (60517/500000)⟩⟩, ⟨.polynomial 83, [34, 92, 21, 43, 94, 57, 59], ⟨689, true, (205867/1000000)⟩⟩, ⟨.polynomial 31, [31, 84, 22, 86, 14, 56, 73], ⟨379, true, (66661/500000)⟩⟩, ⟨.polynomial 32, [29, 85, 88, 64, 104, 1, 73], ⟨67, true, (139903/1000000)⟩⟩, ⟨.polynomial 84, [11, 0, 39], ⟨37, true, (36009/100000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (36009/100000)⟩, ⟨67, true, (139903/1000000)⟩, ⟨379, true, (66661/500000)⟩, ⟨689, true, (205867/1000000)⟩, ⟨268, true, (60517/500000)⟩, ⟨146, true, (5659/31250)⟩, ⟨126, true, (69581/500000)⟩, ⟨47, true, (140331/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (36009/100000)⟩, ⟨67, true, (139903/1000000)⟩, ⟨379, true, (66661/500000)⟩, ⟨689, true, (205867/1000000)⟩, ⟨268, true, (60517/500000)⟩, ⟨146, true, (5659/31250)⟩, ⟨126, true, (69581/500000)⟩, ⟨47, true, (140331/1000000)⟩, ⟨356, true, (83327/500000)⟩, ⟨69, true, (214009/1000000)⟩, ⟨38, true, (107167/1000000)⟩, ⟨16, true, (5403/40000)⟩, ⟨36, true, (14329/125000)⟩, ⟨578, true, (10737/62500)⟩, ⟨357, true, (151077/1000000)⟩, ⟨157, true, (48459/500000)⟩, ⟨345, true, (128707/1000000)⟩, ⟨358, true, (36263/250000)⟩, ⟨15, true, (128999/1000000)⟩, ⟨569, true, (146067/500000)⟩, ⟨489, true, (331533/1000000)⟩, ⟨149, true, (154809/500000)⟩, ⟨139, true, (77147/200000)⟩, ⟨138, true, (12043/40000)⟩, ⟨247, true, (78247/250000)⟩, ⟨237, true, (81709/250000)⟩, ⟨48, true, (10589/31250)⟩, ⟨25, true, (409807/1000000)⟩, ⟨135, true, (141081/200000)⟩, ⟨249, true, (11031/15625)⟩, ⟨58, true, (740481/1000000)⟩, ⟨35, true, (141081/200000)⟩, ⟨167, true, (152519/1000000)⟩, ⟨367, true, (21111/200000)⟩, ⟨137, true, (375329/1000000)⟩, ⟨378, true, (37579/250000)⟩, ⟨78, true, (196567/500000)⟩, ⟨56, false, (33453/62500)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 52, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 34, [7, 70, 59], ⟨45, true, (326331/1000000)⟩⟩, ⟨.polynomial 35, [71, 2, 55], ⟨56, true, (325903/1000000)⟩⟩, ⟨.polynomial 85, [0, 50, 70], ⟨568, false, (57199/125000)⟩⟩, ⟨.polynomial 37, [14, 71, 55], ⟨18, true, (12843/40000)⟩⟩, ⟨.polynomial 94, [72, 13, 7], ⟨89, true, (128219/250000)⟩⟩, ⟨.polynomial 87, [64, 62, 20], ⟨145, true, (141459/500000)⟩⟩, ⟨.polynomial 46, [21, 60, 38], ⟨156, true, (342437/1000000)⟩⟩, ⟨.polynomial 49, [26, 44], ⟨59, true, (27857/200000)⟩⟩]
def state44 : List Endpoint := [⟨59, true, (27857/200000)⟩, ⟨156, true, (342437/1000000)⟩, ⟨145, true, (141459/500000)⟩, ⟨89, true, (128219/250000)⟩, ⟨18, true, (12843/40000)⟩, ⟨568, false, (57199/125000)⟩, ⟨56, true, (325903/1000000)⟩, ⟨45, true, (326331/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [2], ⟨134, false, (358541/500000)⟩⟩, ⟨.polynomial 53, [25], ⟨135, false, (871293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 18, 8, 22, 79, 32, 65], ⟨169, true, (100923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [61, 25, 81, 11, 29, 39], ⟨157, true, (97081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 26, 82, 12, 81, 34, 67], ⟨179, true, (6203/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [51, 46, 14, 25, 43, 30, 26], ⟨568, true, (50013/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 74, 23, 26, 40, 76, 34], ⟨468, true, (76759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [64, 75, 24, 27, 51, 50, 66], ⟨678, true, (14143/100000)⟩⟩]
def state45 : List Endpoint := [⟨678, true, (14143/100000)⟩, ⟨468, true, (76759/500000)⟩, ⟨568, true, (50013/200000)⟩, ⟨179, true, (6203/50000)⟩, ⟨157, true, (97081/1000000)⟩, ⟨169, true, (100923/500000)⟩, ⟨135, false, (871293/1000000)⟩, ⟨134, false, (358541/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [53, 70, 17, 86, 47, 24], ⟨357, true, (151521/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 71, 18, 87, 43, 75, 2], ⟨478, true, (146231/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [55, 72, 19, 88, 48, 4], ⟨578, true, (43027/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [67, 5, 87, 17, 67], ⟨56, false, (53343/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [68, 1, 56, 90, 68], ⟨78, false, (611387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 89, 22, 94, 46, 88], ⟨236, true, (128569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 27, 28, 88, 89, 84, 45], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [67, 75, 27, 29, 47, 80, 5], ⟨467, true, (127373/1000000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (127373/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128569/1000000)⟩, ⟨78, false, (611387/1000000)⟩, ⟨56, false, (53343/100000)⟩, ⟨578, true, (43027/250000)⟩, ⟨478, true, (146231/1000000)⟩, ⟨357, true, (151521/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [68, 76, 28, 30, 53, 45, 44], ⟨469, true, (358849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 18, 86, 33, 15], ⟨156, false, (611639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 14, 60, 9, 99, 53, 98], ⟨27, true, (229471/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [70, 79, 4, 88, 29, 14, 78], ⟨679, true, (10629/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 16, 85, 87, 54, 58, 24], ⟨78, true, (197187/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 61, 83, 17, 46, 52, 6], ⟨378, true, (9427/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 81, 83, 11, 58, 53, 52], ⟨137, true, (11771/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 82, 84, 12, 39, 8, 91], ⟨367, true, (1059/10000)⟩⟩]
def state47 : List Endpoint := [⟨367, true, (1059/10000)⟩, ⟨137, true, (11771/31250)⟩, ⟨378, true, (9427/62500)⟩, ⟨78, true, (197187/500000)⟩, ⟨679, true, (10629/100000)⟩, ⟨27, true, (229471/1000000)⟩, ⟨156, false, (611639/1000000)⟩, ⟨469, true, (358849/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨367, true, (1059/10000)⟩, ⟨137, true, (11771/31250)⟩, ⟨378, true, (9427/62500)⟩, ⟨78, true, (197187/500000)⟩, ⟨679, true, (10629/100000)⟩, ⟨27, true, (229471/1000000)⟩, ⟨469, true, (358849/1000000)⟩, ⟨467, true, (127373/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128569/1000000)⟩, ⟨78, false, (611387/1000000)⟩, ⟨56, false, (53343/100000)⟩, ⟨578, true, (43027/250000)⟩, ⟨478, true, (146231/1000000)⟩, ⟨357, true, (151521/1000000)⟩, ⟨678, true, (14143/100000)⟩, ⟨468, true, (76759/500000)⟩, ⟨568, true, (50013/200000)⟩, ⟨179, true, (6203/50000)⟩, ⟨157, true, (97081/1000000)⟩, ⟨169, true, (100923/500000)⟩, ⟨135, false, (871293/1000000)⟩, ⟨134, false, (358541/500000)⟩, ⟨59, true, (27857/200000)⟩, ⟨156, true, (342437/1000000)⟩, ⟨89, true, (128219/250000)⟩, ⟨18, true, (12843/40000)⟩, ⟨568, false, (57199/125000)⟩, ⟨56, true, (325903/1000000)⟩, ⟨45, true, (326331/1000000)⟩, ⟨379, true, (66661/500000)⟩, ⟨356, true, (83327/500000)⟩, ⟨38, true, (107167/1000000)⟩, ⟨345, true, (128707/1000000)⟩, ⟨489, true, (331533/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 40, 42, 48, 52, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [36, 47, 49, 12, 24, 48, 20], ⟨167, true, (38439/250000)⟩⟩, ⟨.polynomial 95, [35, 39], ⟨148, true, (116059/500000)⟩⟩, ⟨.polynomial 54, [2, 52], ⟨35, true, (2823/4000)⟩⟩, ⟨.polynomial 55, [53, 18], ⟨58, true, (4633/6250)⟩⟩, ⟨.polynomial 56, [63, 8], ⟨249, true, (35307/50000)⟩⟩, ⟨.polynomial 57, [5, 55], ⟨135, true, (2823/4000)⟩⟩, ⟨.polynomial 0, [11, 72, 66], ⟨25, true, (415471/1000000)⟩⟩, ⟨.polynomial 58, [74, 71, 23], ⟨48, true, (169759/500000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (169759/500000)⟩, ⟨25, true, (415471/1000000)⟩, ⟨135, true, (2823/4000)⟩, ⟨249, true, (35307/50000)⟩, ⟨58, true, (4633/6250)⟩, ⟨35, true, (2823/4000)⟩, ⟨148, true, (116059/500000)⟩, ⟨167, true, (38439/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [17, 69, 39], ⟨235, true, (388223/1000000)⟩⟩, ⟨.polynomial 63, [18, 68, 9], ⟨237, true, (327469/1000000)⟩⟩, ⟨.polynomial 64, [72, 69, 17], ⟨247, true, (313373/1000000)⟩⟩, ⟨.polynomial 65, [25, 41, 60], ⟨359, true, (377843/1000000)⟩⟩, ⟨.polynomial 66, [69, 20, 60], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 67, [70, 69, 33], ⟨139, true, (193923/500000)⟩⟩, ⟨.polynomial 68, [67, 66, 32], ⟨149, true, (15503/50000)⟩⟩, ⟨.polynomial 69, [28, 67, 62], ⟨489, true, (332231/1000000)⟩⟩]
def state49 : List Endpoint := [⟨489, true, (332231/1000000)⟩, ⟨149, true, (15503/50000)⟩, ⟨139, true, (193923/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (377843/1000000)⟩, ⟨247, true, (313373/1000000)⟩, ⟨237, true, (327469/1000000)⟩, ⟨235, true, (388223/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 70, [35, 66, 15], ⟨156, true, (343837/1000000)⟩⟩, ⟨.polynomial 71, [67, 66, 21], ⟨569, true, (29229/100000)⟩⟩, ⟨.polynomial 3, [87, 14, 11, 50, 64], ⟨28, true, (129451/1000000)⟩⟩, ⟨.polynomial 5, [15, 84, 42, 45, 62], ⟨15, true, (5187/40000)⟩⟩, ⟨.polynomial 9, [53, 7, 78, 14, 42], ⟨358, true, (145569/1000000)⟩⟩, ⟨.polynomial 89, [18, 75, 50, 0, 65], ⟨345, true, (3227/25000)⟩⟩, ⟨.polynomial 73, [2, 36, 88, 16, 68], ⟨157, true, (973/10000)⟩⟩, ⟨.polynomial 90, [20, 73, 89, 54, 34], ⟨357, true, (152097/1000000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (152097/1000000)⟩, ⟨157, true, (973/10000)⟩, ⟨345, true, (3227/25000)⟩, ⟨358, true, (145569/1000000)⟩, ⟨15, true, (5187/40000)⟩, ⟨28, true, (129451/1000000)⟩, ⟨569, true, (29229/100000)⟩, ⟨156, true, (343837/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 91, [90, 41, 20, 74, 35], ⟨578, true, (86417/500000)⟩⟩, ⟨.polynomial 96, [53, 33, 89, 56, 52], ⟨36, true, (115829/1000000)⟩⟩, ⟨.polynomial 75, [54, 74, 90, 9, 53], ⟨16, true, (34029/250000)⟩⟩, ⟨.polynomial 77, [8, 6, 23, 90, 69], ⟨38, true, (6721/62500)⟩⟩, ⟨.polynomial 78, [79, 2, 14, 56, 16, 1, 49], ⟨69, true, (216463/1000000)⟩⟩, ⟨.polynomial 79, [79, 1, 29, 25, 5, 93, 39], ⟨356, true, (41973/250000)⟩⟩, ⟨.polynomial 27, [10, 43, 56, 85, 26, 83, 67], ⟨47, true, (70383/500000)⟩⟩, ⟨.polynomial 92, [100, 14, 22, 4, 24, 88, 77], ⟨126, true, (28171/200000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (28171/200000)⟩, ⟨47, true, (70383/500000)⟩, ⟨356, true, (41973/250000)⟩, ⟨69, true, (216463/1000000)⟩, ⟨38, true, (6721/62500)⟩, ⟨16, true, (34029/250000)⟩, ⟨36, true, (115829/1000000)⟩, ⟨578, true, (86417/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 93, [101, 49, 23, 96, 25, 40, 78], ⟨268, true, (122273/1000000)⟩⟩, ⟨.polynomial 83, [31, 89, 20, 39, 91, 53, 55], ⟨689, true, (206949/1000000)⟩⟩, ⟨.polynomial 31, [28, 81, 21, 83, 13, 52, 71], ⟨379, true, (133513/1000000)⟩⟩, ⟨.polynomial 32, [63, 82, 85, 60, 101, 1, 71], ⟨67, true, (35229/250000)⟩⟩, ⟨.polynomial 84, [10, 0, 36], ⟨37, true, (72529/200000)⟩⟩, ⟨.polynomial 34, [6, 103, 92], ⟨45, true, (163383/500000)⟩⟩, ⟨.polynomial 35, [104, 2, 88], ⟨56, true, (81729/250000)⟩⟩, ⟨.polynomial 85, [0, 83, 103], ⟨568, false, (456579/1000000)⟩⟩]
def state52 : List Endpoint := [⟨568, false, (456579/1000000)⟩, ⟨56, true, (81729/250000)⟩, ⟨45, true, (163383/500000)⟩, ⟨37, true, (72529/200000)⟩, ⟨67, true, (35229/250000)⟩, ⟨379, true, (133513/1000000)⟩, ⟨689, true, (206949/1000000)⟩, ⟨268, true, (122273/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨568, false, (456579/1000000)⟩, ⟨56, true, (81729/250000)⟩, ⟨45, true, (163383/500000)⟩, ⟨37, true, (72529/200000)⟩, ⟨67, true, (35229/250000)⟩, ⟨379, true, (133513/1000000)⟩, ⟨689, true, (206949/1000000)⟩, ⟨268, true, (122273/1000000)⟩, ⟨126, true, (28171/200000)⟩, ⟨356, true, (41973/250000)⟩, ⟨69, true, (216463/1000000)⟩, ⟨38, true, (6721/62500)⟩, ⟨16, true, (34029/250000)⟩, ⟨36, true, (115829/1000000)⟩, ⟨578, true, (86417/500000)⟩, ⟨357, true, (152097/1000000)⟩, ⟨157, true, (973/10000)⟩, ⟨345, true, (3227/25000)⟩, ⟨358, true, (145569/1000000)⟩, ⟨15, true, (5187/40000)⟩, ⟨569, true, (29229/100000)⟩, ⟨489, true, (332231/1000000)⟩, ⟨149, true, (15503/50000)⟩, ⟨139, true, (193923/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨247, true, (313373/1000000)⟩, ⟨237, true, (327469/1000000)⟩, ⟨48, true, (169759/500000)⟩, ⟨25, true, (415471/1000000)⟩, ⟨135, true, (2823/4000)⟩, ⟨249, true, (35307/50000)⟩, ⟨58, true, (4633/6250)⟩, ⟨35, true, (2823/4000)⟩, ⟨167, true, (38439/250000)⟩, ⟨367, true, (1059/10000)⟩, ⟨137, true, (11771/31250)⟩, ⟨378, true, (9427/62500)⟩, ⟨78, true, (197187/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (53343/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 48, 51, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [12, 69, 53], ⟨18, true, (80529/250000)⟩⟩, ⟨.polynomial 94, [70, 11, 7], ⟨89, true, (129103/250000)⟩⟩, ⟨.polynomial 87, [62, 60, 18], ⟨145, true, (2833/10000)⟩⟩, ⟨.polynomial 46, [19, 58, 36], ⟨156, true, (43007/125000)⟩⟩, ⟨.polynomial 49, [24, 43], ⟨59, true, (139879/1000000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (7167/10000)⟩⟩, ⟨.polynomial 53, [23], ⟨135, false, (21773/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 16, 8, 20, 77, 30, 63], ⟨169, true, (50743/250000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (50743/250000)⟩, ⟨135, false, (21773/25000)⟩, ⟨134, false, (7167/10000)⟩, ⟨59, true, (139879/1000000)⟩, ⟨156, true, (43007/125000)⟩, ⟨145, true, (2833/10000)⟩, ⟨89, true, (129103/250000)⟩, ⟨18, true, (80529/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 23, 79, 11, 27, 37], ⟨157, true, (19477/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 24, 80, 12, 79, 32, 65], ⟨179, true, (31071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 44, 14, 23, 41, 28, 24], ⟨568, true, (50221/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [61, 72, 21, 24, 38, 74, 32], ⟨468, true, (30807/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [62, 73, 22, 25, 49, 48, 64], ⟨678, true, (141873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 68, 17, 84, 45, 22], ⟨357, true, (152313/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 69, 18, 85, 41, 73, 2], ⟨478, true, (146619/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 70, 19, 86, 46, 4], ⟨578, true, (34603/200000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (34603/200000)⟩, ⟨478, true, (146619/1000000)⟩, ⟨357, true, (152313/1000000)⟩, ⟨678, true, (141873/1000000)⟩, ⟨468, true, (30807/200000)⟩, ⟨568, true, (50221/200000)⟩, ⟨179, true, (31071/250000)⟩, ⟨157, true, (19477/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 5, 85, 17, 65], ⟨56, false, (53239/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 1, 54, 88, 66], ⟨78, false, (7631/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 87, 22, 92, 44, 86], ⟨236, true, (64359/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 72, 26, 27, 44, 77, 4], ⟨467, true, (31899/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [66, 73, 27, 28, 50, 42, 41], ⟨469, true, (89837/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 17, 83, 30, 14], ⟨156, false, (152507/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 13, 57, 8, 96, 50, 95], ⟨27, true, (58117/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [68, 76, 61, 85, 28, 13, 75], ⟨679, true, (106369/1000000)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (106369/1000000)⟩, ⟨27, true, (58117/250000)⟩, ⟨156, false, (152507/250000)⟩, ⟨469, true, (89837/250000)⟩, ⟨467, true, (31899/250000)⟩, ⟨236, true, (64359/500000)⟩, ⟨78, false, (7631/12500)⟩, ⟨56, false, (53239/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 15, 82, 84, 51, 55, 23], ⟨78, true, (395319/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 58, 80, 16, 43, 49, 63], ⟨378, true, (75559/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 78, 80, 10, 55, 50, 49], ⟨137, true, (4717/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [68, 79, 81, 11, 36, 65, 88], ⟨367, true, (53033/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [69, 80, 82, 12, 24, 81, 20], ⟨167, true, (193/1250)⟩⟩, ⟨.polynomial 95, [50, 72], ⟨148, true, (116303/500000)⟩⟩, ⟨.polynomial 54, [2, 85], ⟨35, true, (176479/250000)⟩⟩, ⟨.polynomial 55, [86, 18], ⟨58, true, (741723/1000000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (741723/1000000)⟩, ⟨35, true, (176479/250000)⟩, ⟨148, true, (116303/500000)⟩, ⟨167, true, (193/1250)⟩, ⟨367, true, (53033/500000)⟩, ⟨137, true, (4717/12500)⟩, ⟨378, true, (75559/500000)⟩, ⟨78, true, (395319/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨58, true, (741723/1000000)⟩, ⟨35, true, (176479/250000)⟩, ⟨148, true, (116303/500000)⟩, ⟨167, true, (193/1250)⟩, ⟨367, true, (53033/500000)⟩, ⟨137, true, (4717/12500)⟩, ⟨378, true, (75559/500000)⟩, ⟨78, true, (395319/1000000)⟩, ⟨679, true, (106369/1000000)⟩, ⟨27, true, (58117/250000)⟩, ⟨469, true, (89837/250000)⟩, ⟨467, true, (31899/250000)⟩, ⟨236, true, (64359/500000)⟩, ⟨78, false, (7631/12500)⟩, ⟨56, false, (53239/100000)⟩, ⟨478, true, (146619/1000000)⟩, ⟨357, true, (152313/1000000)⟩, ⟨468, true, (30807/200000)⟩, ⟨568, true, (50221/200000)⟩, ⟨179, true, (31071/250000)⟩, ⟨157, true, (19477/200000)⟩, ⟨169, true, (50743/250000)⟩, ⟨135, false, (21773/25000)⟩, ⟨134, false, (7167/10000)⟩, ⟨59, true, (139879/1000000)⟩, ⟨89, true, (129103/250000)⟩, ⟨18, true, (80529/250000)⟩, ⟨568, false, (456579/1000000)⟩, ⟨56, true, (81729/250000)⟩, ⟨45, true, (163383/500000)⟩, ⟨379, true, (133513/1000000)⟩, ⟨356, true, (41973/250000)⟩, ⟨38, true, (6721/62500)⟩, ⟨345, true, (3227/25000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 37, 41, 43, 49, 56, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [60, 8], ⟨249, true, (706219/1000000)⟩⟩, ⟨.polynomial 57, [5, 52], ⟨135, true, (176479/250000)⟩⟩, ⟨.polynomial 0, [11, 69, 63], ⟨25, true, (104617/250000)⟩⟩, ⟨.polynomial 58, [71, 68, 20], ⟨48, true, (68007/200000)⟩⟩, ⟨.polynomial 62, [16, 66, 35], ⟨235, true, (38961/100000)⟩⟩, ⟨.polynomial 63, [17, 65, 9], ⟨237, true, (40973/125000)⟩⟩, ⟨.polynomial 64, [69, 66, 17], ⟨247, true, (78399/250000)⟩⟩, ⟨.polynomial 65, [23, 37, 57], ⟨359, true, (189413/500000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (189413/500000)⟩, ⟨247, true, (78399/250000)⟩, ⟨237, true, (40973/125000)⟩, ⟨235, true, (38961/100000)⟩, ⟨48, true, (68007/200000)⟩, ⟨25, true, (104617/250000)⟩, ⟨135, true, (176479/250000)⟩, ⟨249, true, (706219/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 67, [66, 65, 29], ⟨139, true, (97243/250000)⟩⟩, ⟨.polynomial 68, [63, 62, 28], ⟨149, true, (77571/250000)⟩⟩, ⟨.polynomial 69, [25, 63, 58], ⟨489, true, (332619/1000000)⟩⟩, ⟨.polynomial 70, [31, 62, 14], ⟨156, true, (68957/200000)⟩⟩, ⟨.polynomial 71, [63, 62, 20], ⟨569, true, (292369/1000000)⟩⟩, ⟨.polynomial 3, [83, 13, 10, 45, 60], ⟨28, true, (130041/1000000)⟩⟩, ⟨.polynomial 5, [14, 80, 38, 40, 58], ⟨15, true, (65053/500000)⟩⟩, ⟨.polynomial 9, [48, 49, 74, 13, 38], ⟨358, true, (5833/40000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (5833/40000)⟩, ⟨15, true, (65053/500000)⟩, ⟨28, true, (130041/1000000)⟩, ⟨569, true, (292369/1000000)⟩, ⟨156, true, (68957/200000)⟩, ⟨489, true, (332619/1000000)⟩, ⟨149, true, (77571/250000)⟩, ⟨139, true, (97243/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 89, [17, 71, 45, 0, 61], ⟨345, true, (25853/200000)⟩⟩, ⟨.polynomial 73, [2, 33, 84, 15, 64], ⟨157, true, (9751/100000)⟩⟩, ⟨.polynomial 90, [19, 69, 85, 49, 32], ⟨357, true, (477/3125)⟩⟩, ⟨.polynomial 91, [86, 37, 19, 70, 33], ⟨578, true, (173431/1000000)⟩⟩, ⟨.polynomial 96, [48, 55, 85, 51, 47], ⟨36, true, (58297/500000)⟩⟩, ⟨.polynomial 75, [49, 70, 86, 9, 48], ⟨16, true, (136817/1000000)⟩⟩, ⟨.polynomial 77, [8, 6, 22, 86, 65], ⟨38, true, (107733/1000000)⟩⟩, ⟨.polynomial 78, [75, 2, 14, 51, 15, 1, 45], ⟨69, true, (217969/1000000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (217969/1000000)⟩, ⟨38, true, (107733/1000000)⟩, ⟨16, true, (136817/1000000)⟩, ⟨36, true, (58297/500000)⟩, ⟨578, true, (173431/1000000)⟩, ⟨357, true, (477/3125)⟩, ⟨157, true, (9751/100000)⟩, ⟨345, true, (25853/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 79, [75, 1, 28, 24, 5, 89, 37], ⟨356, true, (168533/1000000)⟩⟩, ⟨.polynomial 27, [10, 40, 51, 81, 25, 79, 63], ⟨47, true, (141067/1000000)⟩⟩, ⟨.polynomial 92, [96, 14, 21, 4, 23, 84, 73], ⟨126, true, (141801/1000000)⟩⟩, ⟨.polynomial 93, [97, 45, 22, 92, 24, 62, 74], ⟨268, true, (30731/250000)⟩⟩, ⟨.polynomial 83, [30, 85, 62, 38, 87, 49, 51], ⟨689, true, (103739/500000)⟩⟩, ⟨.polynomial 31, [27, 77, 63, 79, 13, 48, 67], ⟨379, true, (133609/1000000)⟩⟩, ⟨.polynomial 32, [58, 78, 81, 55, 97, 1, 67], ⟨67, true, (177/1250)⟩⟩, ⟨.polynomial 84, [10, 0, 35], ⟨37, true, (18213/50000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (18213/50000)⟩, ⟨67, true, (177/1250)⟩, ⟨379, true, (133609/1000000)⟩, ⟨689, true, (103739/500000)⟩, ⟨268, true, (30731/250000)⟩, ⟨126, true, (141801/1000000)⟩, ⟨47, true, (141067/1000000)⟩, ⟨356, true, (168533/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 34, [6, 99, 88], ⟨45, true, (327067/1000000)⟩⟩, ⟨.polynomial 35, [100, 2, 84], ⟨56, true, (819/2500)⟩⟩, ⟨.polynomial 85, [0, 79, 99], ⟨568, false, (91179/200000)⟩⟩, ⟨.polynomial 37, [13, 100, 84], ⟨18, true, (322817/1000000)⟩⟩, ⟨.polynomial 94, [101, 12, 7], ⟨89, true, (518447/1000000)⟩⟩, ⟨.polynomial 87, [93, 91, 19], ⟨145, true, (28351/100000)⟩⟩, ⟨.polynomial 46, [20, 89, 41], ⟨156, true, (34491/100000)⟩⟩, ⟨.polynomial 49, [26, 53], ⟨59, true, (70107/500000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (70107/500000)⟩, ⟨156, true, (34491/100000)⟩, ⟨145, true, (28351/100000)⟩, ⟨89, true, (518447/1000000)⟩, ⟨18, true, (322817/1000000)⟩, ⟨568, false, (91179/200000)⟩, ⟨56, true, (819/2500)⟩, ⟨45, true, (327067/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨59, true, (70107/500000)⟩, ⟨156, true, (34491/100000)⟩, ⟨145, true, (28351/100000)⟩, ⟨89, true, (518447/1000000)⟩, ⟨18, true, (322817/1000000)⟩, ⟨568, false, (91179/200000)⟩, ⟨56, true, (819/2500)⟩, ⟨45, true, (327067/1000000)⟩, ⟨37, true, (18213/50000)⟩, ⟨67, true, (177/1250)⟩, ⟨379, true, (133609/1000000)⟩, ⟨268, true, (30731/250000)⟩, ⟨126, true, (141801/1000000)⟩, ⟨356, true, (168533/1000000)⟩, ⟨69, true, (217969/1000000)⟩, ⟨38, true, (107733/1000000)⟩, ⟨36, true, (58297/500000)⟩, ⟨578, true, (173431/1000000)⟩, ⟨357, true, (477/3125)⟩, ⟨345, true, (25853/200000)⟩, ⟨358, true, (5833/40000)⟩, ⟨15, true, (65053/500000)⟩, ⟨489, true, (332619/1000000)⟩, ⟨149, true, (77571/250000)⟩, ⟨139, true, (97243/250000)⟩, ⟨247, true, (78399/250000)⟩, ⟨237, true, (40973/125000)⟩, ⟨48, true, (68007/200000)⟩, ⟨25, true, (104617/250000)⟩, ⟨135, true, (176479/250000)⟩, ⟨249, true, (706219/1000000)⟩, ⟨58, true, (741723/1000000)⟩, ⟨35, true, (176479/250000)⟩, ⟨167, true, (193/1250)⟩, ⟨367, true, (53033/500000)⟩, ⟨137, true, (4717/12500)⟩, ⟨378, true, (75559/500000)⟩, ⟨78, true, (395319/1000000)⟩, ⟨56, false, (53239/100000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 52, [2], ⟨134, false, (71649/100000)⟩⟩, ⟨.polynomial 53, [20], ⟨135, false, (174147/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 15, 8, 18, 73, 26, 59], ⟨169, true, (203623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [55, 21, 75, 11, 24, 32], ⟨157, true, (48779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 22, 76, 12, 75, 28, 61], ⟨179, true, (124403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [46, 39, 14, 21, 36, 25, 22], ⟨568, true, (251647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 68, 20, 22, 33, 70, 28], ⟨468, true, (2412/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [58, 69, 21, 23, 44, 43, 60], ⟨678, true, (142159/1000000)⟩⟩]
def state62 : List Endpoint := [⟨678, true, (142159/1000000)⟩, ⟨468, true, (2412/15625)⟩, ⟨568, true, (251647/1000000)⟩, ⟨179, true, (124403/1000000)⟩, ⟨157, true, (48779/500000)⟩, ⟨169, true, (203623/1000000)⟩, ⟨135, false, (174147/200000)⟩, ⟨134, false, (71649/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [46, 64, 17, 80, 40, 21], ⟨357, true, (9547/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [47, 65, 18, 81, 36, 69, 2], ⟨478, true, (146873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [48, 66, 19, 82, 41, 4], ⟨578, true, (6941/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [61, 5, 81, 17, 61], ⟨56, false, (66481/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [62, 1, 49, 84, 62], ⟨78, false, (60997/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 83, 22, 88, 39, 82], ⟨236, true, (32199/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 68, 25, 26, 39, 73, 4], ⟨467, true, (7983/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [62, 69, 26, 27, 45, 38, 37], ⟨469, true, (35961/100000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (35961/100000)⟩, ⟨467, true, (7983/62500)⟩, ⟨236, true, (32199/250000)⟩, ⟨78, false, (60997/100000)⟩, ⟨56, false, (66481/125000)⟩, ⟨578, true, (6941/40000)⟩, ⟨478, true, (146873/1000000)⟩, ⟨357, true, (9547/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 17, 79, 29, 14], ⟨156, false, (304601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 13, 52, 8, 92, 45, 91], ⟨27, true, (234051/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [64, 72, 58, 81, 28, 13, 71], ⟨679, true, (10641/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 15, 78, 80, 46, 50, 23], ⟨78, true, (7919/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 53, 76, 16, 40, 59, 60], ⟨378, true, (4727/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 74, 76, 10, 50, 60, 45], ⟨137, true, (37773/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 75, 77, 11, 35, 62, 84], ⟨367, true, (106153/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [65, 76, 78, 12, 24, 77, 20], ⟨167, true, (3869/25000)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (3869/25000)⟩, ⟨367, true, (106153/1000000)⟩, ⟨137, true, (37773/100000)⟩, ⟨378, true, (4727/31250)⟩, ⟨78, true, (7919/20000)⟩, ⟨679, true, (10641/100000)⟩, ⟨27, true, (234051/1000000)⟩, ⟨156, false, (304601/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 95, [46, 68], ⟨148, true, (116439/500000)⟩⟩, ⟨.polynomial 54, [2, 81], ⟨35, true, (706003/1000000)⟩⟩, ⟨.polynomial 55, [82, 18], ⟨58, true, (742009/1000000)⟩⟩, ⟨.polynomial 56, [92, 8], ⟨249, true, (35313/50000)⟩⟩, ⟨.polynomial 57, [5, 84], ⟨135, true, (706003/1000000)⟩⟩, ⟨.polynomial 0, [11, 101, 95], ⟨25, true, (420051/1000000)⟩⟩, ⟨.polynomial 58, [103, 100, 23], ⟨48, true, (21273/62500)⟩⟩, ⟨.polynomial 62, [17, 98, 44], ⟨235, true, (390329/1000000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (390329/1000000)⟩, ⟨48, true, (21273/62500)⟩, ⟨25, true, (420051/1000000)⟩, ⟨135, true, (706003/1000000)⟩, ⟨249, true, (35313/50000)⟩, ⟨58, true, (742009/1000000)⟩, ⟨35, true, (706003/1000000)⟩, ⟨148, true, (116439/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨235, true, (390329/1000000)⟩, ⟨48, true, (21273/62500)⟩, ⟨25, true, (420051/1000000)⟩, ⟨135, true, (706003/1000000)⟩, ⟨249, true, (35313/50000)⟩, ⟨58, true, (742009/1000000)⟩, ⟨35, true, (706003/1000000)⟩, ⟨148, true, (116439/500000)⟩, ⟨167, true, (3869/25000)⟩, ⟨367, true, (106153/1000000)⟩, ⟨137, true, (37773/100000)⟩, ⟨378, true, (4727/31250)⟩, ⟨78, true, (7919/20000)⟩, ⟨679, true, (10641/100000)⟩, ⟨469, true, (35961/100000)⟩, ⟨467, true, (7983/62500)⟩, ⟨236, true, (32199/250000)⟩, ⟨78, false, (60997/100000)⟩, ⟨56, false, (66481/125000)⟩, ⟨478, true, (146873/1000000)⟩, ⟨357, true, (9547/62500)⟩, ⟨568, true, (251647/1000000)⟩, ⟨179, true, (124403/1000000)⟩, ⟨157, true, (48779/500000)⟩, ⟨169, true, (203623/1000000)⟩, ⟨135, false, (174147/200000)⟩, ⟨134, false, (71649/100000)⟩, ⟨59, true, (70107/500000)⟩, ⟨89, true, (518447/1000000)⟩, ⟨18, true, (322817/1000000)⟩, ⟨568, false, (91179/200000)⟩, ⟨56, true, (819/2500)⟩, ⟨45, true, (327067/1000000)⟩, ⟨379, true, (133609/1000000)⟩, ⟨356, true, (168533/1000000)⟩, ⟨38, true, (107733/1000000)⟩, ⟨345, true, (25853/200000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 42, 45, 47, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 63, [16, 63, 9], ⟨237, true, (327949/1000000)⟩⟩, ⟨.polynomial 64, [67, 64, 16], ⟨247, true, (4902/15625)⟩⟩, ⟨.polynomial 65, [22, 35, 55], ⟨359, true, (379361/1000000)⟩⟩, ⟨.polynomial 67, [64, 63, 27], ⟨139, true, (389623/1000000)⟩⟩, ⟨.polynomial 68, [61, 60, 26], ⟨149, true, (310403/1000000)⟩⟩, ⟨.polynomial 69, [24, 61, 56], ⟨489, true, (332873/1000000)⟩⟩, ⟨.polynomial 70, [29, 60, 14], ⟨156, true, (172659/500000)⟩⟩, ⟨.polynomial 71, [61, 60, 20], ⟨569, true, (29241/100000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (29241/100000)⟩, ⟨156, true, (172659/500000)⟩, ⟨489, true, (332873/1000000)⟩, ⟨149, true, (310403/1000000)⟩, ⟨139, true, (389623/1000000)⟩, ⟨359, true, (379361/1000000)⟩, ⟨247, true, (4902/15625)⟩, ⟨237, true, (327949/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 3, [81, 13, 10, 43, 58], ⟨28, true, (3259/25000)⟩⟩, ⟨.polynomial 5, [14, 78, 36, 38, 56], ⟨15, true, (32593/250000)⟩⟩, ⟨.polynomial 9, [46, 47, 72, 13, 36], ⟨358, true, (145957/1000000)⟩⟩, ⟨.polynomial 89, [17, 69, 43, 0, 59], ⟨345, true, (64687/500000)⟩⟩, ⟨.polynomial 73, [2, 32, 82, 15, 62], ⟨157, true, (9763/100000)⟩⟩, ⟨.polynomial 90, [19, 67, 83, 47, 31], ⟨357, true, (152923/1000000)⟩⟩, ⟨.polynomial 91, [84, 35, 19, 68, 32], ⟨578, true, (21719/125000)⟩⟩, ⟨.polynomial 96, [46, 53, 83, 49, 45], ⟨36, true, (7317/62500)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (7317/62500)⟩, ⟨578, true, (21719/125000)⟩, ⟨357, true, (152923/1000000)⟩, ⟨157, true, (9763/100000)⟩, ⟨345, true, (64687/500000)⟩, ⟨358, true, (145957/1000000)⟩, ⟨15, true, (32593/250000)⟩, ⟨28, true, (3259/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 75, [47, 68, 84, 9, 46], ⟨16, true, (137271/1000000)⟩⟩, ⟨.polynomial 77, [8, 6, 22, 84, 63], ⟨38, true, (107843/1000000)⟩⟩, ⟨.polynomial 78, [73, 2, 14, 49, 15, 1, 43], ⟨69, true, (218899/1000000)⟩⟩, ⟨.polynomial 79, [73, 1, 28, 24, 5, 87, 36], ⟨356, true, (168889/1000000)⟩⟩, ⟨.polynomial 27, [10, 39, 49, 79, 25, 77, 61], ⟨47, true, (141263/1000000)⟩⟩, ⟨.polynomial 92, [94, 14, 21, 4, 23, 82, 71], ⟨126, true, (7117/50000)⟩⟩, ⟨.polynomial 93, [95, 43, 22, 90, 24, 60, 72], ⟨268, true, (61633/500000)⟩⟩, ⟨.polynomial 83, [30, 83, 60, 37, 85, 47, 49], ⟨689, true, (207769/1000000)⟩⟩]
def state68 : List Endpoint := [⟨689, true, (207769/1000000)⟩, ⟨268, true, (61633/500000)⟩, ⟨126, true, (7117/50000)⟩, ⟨47, true, (141263/1000000)⟩, ⟨356, true, (168889/1000000)⟩, ⟨69, true, (218899/1000000)⟩, ⟨38, true, (107843/1000000)⟩, ⟨16, true, (137271/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 31, [27, 75, 61, 77, 13, 46, 65], ⟨379, true, (133659/1000000)⟩⟩, ⟨.polynomial 32, [56, 76, 79, 53, 95, 1, 65], ⟨67, true, (71003/500000)⟩⟩, ⟨.polynomial 84, [10, 0, 35], ⟨37, true, (365231/1000000)⟩⟩, ⟨.polynomial 34, [6, 97, 86], ⟨45, true, (327263/1000000)⟩⟩, ⟨.polynomial 35, [98, 2, 82], ⟨56, true, (164003/500000)⟩⟩, ⟨.polynomial 85, [0, 77, 97], ⟨568, false, (455489/1000000)⟩⟩, ⟨.polynomial 37, [13, 98, 82], ⟨18, true, (323271/1000000)⟩⟩, ⟨.polynomial 94, [99, 12, 7], ⟨89, true, (129917/250000)⟩⟩]
def state69 : List Endpoint := [⟨89, true, (129917/250000)⟩, ⟨18, true, (323271/1000000)⟩, ⟨568, false, (455489/1000000)⟩, ⟨56, true, (164003/500000)⟩, ⟨45, true, (327263/1000000)⟩, ⟨37, true, (365231/1000000)⟩, ⟨67, true, (71003/500000)⟩, ⟨379, true, (133659/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 87, [91, 89, 19], ⟨145, true, (28363/100000)⟩⟩, ⟨.polynomial 46, [20, 87, 41], ⟨156, true, (34539/100000)⟩⟩, ⟨.polynomial 49, [26, 52], ⟨59, true, (35097/250000)⟩⟩, ⟨.polynomial 52, [2], ⟨134, false, (71637/100000)⟩⟩, ⟨.polynomial 53, [24], ⟨135, false, (435313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 17, 8, 21, 106, 33, 92], ⟨169, true, (204003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 24, 108, 11, 28, 41], ⟨157, true, (12207/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 25, 109, 12, 108, 35, 94], ⟨179, true, (124473/1000000)⟩⟩]
def state70 : List Endpoint := [⟨179, true, (124473/1000000)⟩, ⟨157, true, (12207/125000)⟩, ⟨169, true, (204003/1000000)⟩, ⟨135, false, (435313/500000)⟩, ⟨134, false, (71637/100000)⟩, ⟨59, true, (35097/250000)⟩, ⟨156, true, (34539/100000)⟩, ⟨145, true, (28363/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨179, true, (124473/1000000)⟩, ⟨157, true, (12207/125000)⟩, ⟨169, true, (204003/1000000)⟩, ⟨135, false, (435313/500000)⟩, ⟨134, false, (71637/100000)⟩, ⟨59, true, (35097/250000)⟩, ⟨156, true, (34539/100000)⟩, ⟨89, true, (129917/250000)⟩, ⟨18, true, (323271/1000000)⟩, ⟨568, false, (455489/1000000)⟩, ⟨56, true, (164003/500000)⟩, ⟨45, true, (327263/1000000)⟩, ⟨67, true, (71003/500000)⟩, ⟨379, true, (133659/1000000)⟩, ⟨268, true, (61633/500000)⟩, ⟨126, true, (7117/50000)⟩, ⟨356, true, (168889/1000000)⟩, ⟨69, true, (218899/1000000)⟩, ⟨38, true, (107843/1000000)⟩, ⟨36, true, (7317/62500)⟩, ⟨578, true, (21719/125000)⟩, ⟨345, true, (64687/500000)⟩, ⟨358, true, (145957/1000000)⟩, ⟨489, true, (332873/1000000)⟩, ⟨149, true, (310403/1000000)⟩, ⟨139, true, (389623/1000000)⟩, ⟨247, true, (4902/15625)⟩, ⟨237, true, (327949/1000000)⟩, ⟨48, true, (21273/62500)⟩, ⟨25, true, (420051/1000000)⟩, ⟨135, true, (706003/1000000)⟩, ⟨249, true, (35313/50000)⟩, ⟨58, true, (742009/1000000)⟩, ⟨35, true, (706003/1000000)⟩, ⟨167, true, (3869/25000)⟩, ⟨367, true, (106153/1000000)⟩, ⟨137, true, (37773/100000)⟩, ⟨378, true, (4727/31250)⟩, ⟨78, true, (7919/20000)⟩, ⟨56, false, (66481/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨145, false, (8717053/15687500)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 28, 29, 34, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [42, 35, 12, 19, 32, 22, 20], ⟨568, true, (31493/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [53, 64, 18, 20, 29, 66, 24], ⟨468, true, (154579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [54, 65, 19, 21, 40, 39, 56], ⟨678, true, (71167/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [42, 60, 15, 76, 36, 19], ⟨357, true, (30597/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 61, 16, 77, 32, 65, 2], ⟨478, true, (147023/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [44, 62, 17, 78, 37, 4], ⟨578, true, (43451/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [57, 5, 77, 16, 57], ⟨56, false, (531551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [58, 1, 45, 80, 58], ⟨78, false, (609691/1000000)⟩⟩]
def state71 : List Endpoint := [⟨78, false, (609691/1000000)⟩, ⟨56, false, (531551/1000000)⟩, ⟨578, true, (43451/250000)⟩, ⟨478, true, (147023/1000000)⟩, ⟨357, true, (30597/200000)⟩, ⟨678, true, (71167/500000)⟩, ⟨468, true, (154579/1000000)⟩, ⟨568, true, (31493/125000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 79, 20, 84, 35, 78], ⟨236, true, (64419/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [57, 64, 23, 24, 35, 69, 4], ⟨467, true, (63903/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [58, 65, 24, 25, 41, 34, 33], ⟨469, true, (359759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 17, 75, 27, 14], ⟨156, false, (608737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 13, 48, 8, 88, 41, 87], ⟨27, true, (117447/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [60, 68, 54, 77, 26, 13, 67], ⟨679, true, (106433/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 15, 74, 76, 42, 46, 22], ⟨78, true, (198179/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 49, 72, 16, 37, 55, 56], ⟨378, true, (151343/1000000)⟩⟩]
def state72 : List Endpoint := [⟨378, true, (151343/1000000)⟩, ⟨78, true, (198179/500000)⟩, ⟨679, true, (106433/1000000)⟩, ⟨27, true, (117447/500000)⟩, ⟨156, false, (608737/1000000)⟩, ⟨469, true, (359759/1000000)⟩, ⟨467, true, (63903/500000)⟩, ⟨236, true, (64419/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 70, 72, 10, 46, 56, 41], ⟨137, true, (377941/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 71, 73, 11, 33, 58, 80], ⟨367, true, (106201/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 72, 74, 12, 24, 73, 20], ⟨167, true, (30993/200000)⟩⟩, ⟨.polynomial 95, [42, 64], ⟨148, true, (7283/31250)⟩⟩, ⟨.polynomial 54, [2, 77], ⟨35, true, (706051/1000000)⟩⟩, ⟨.polynomial 55, [78, 18], ⟨58, true, (92773/125000)⟩⟩, ⟨.polynomial 56, [88, 8], ⟨249, true, (706283/1000000)⟩⟩, ⟨.polynomial 57, [5, 80], ⟨135, true, (706051/1000000)⟩⟩]
def state73 : List Endpoint := [⟨135, true, (706051/1000000)⟩, ⟨249, true, (706283/1000000)⟩, ⟨58, true, (92773/125000)⟩, ⟨35, true, (706051/1000000)⟩, ⟨148, true, (7283/31250)⟩, ⟨167, true, (30993/200000)⟩, ⟨367, true, (106201/1000000)⟩, ⟨137, true, (377941/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 0, [11, 97, 91], ⟨25, true, (210447/500000)⟩⟩, ⟨.polynomial 58, [99, 96, 23], ⟨48, true, (340579/1000000)⟩⟩, ⟨.polynomial 62, [17, 94, 42], ⟨235, true, (390727/1000000)⟩⟩, ⟨.polynomial 63, [18, 93, 9], ⟨237, true, (328039/1000000)⟩⟩, ⟨.polynomial 64, [97, 94, 18], ⟨247, true, (156903/500000)⟩⟩, ⟨.polynomial 65, [25, 42, 85], ⟨359, true, (94911/250000)⟩⟩, ⟨.polynomial 67, [94, 93, 32], ⟨139, true, (390003/1000000)⟩⟩, ⟨.polynomial 68, [91, 90, 31], ⟨149, true, (310473/1000000)⟩⟩]
def state74 : List Endpoint := [⟨149, true, (310473/1000000)⟩, ⟨139, true, (390003/1000000)⟩, ⟨359, true, (94911/250000)⟩, ⟨247, true, (156903/500000)⟩, ⟨237, true, (328039/1000000)⟩, ⟨235, true, (390727/1000000)⟩, ⟨48, true, (340579/1000000)⟩, ⟨25, true, (210447/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨149, true, (310473/1000000)⟩, ⟨139, true, (390003/1000000)⟩, ⟨359, true, (94911/250000)⟩, ⟨247, true, (156903/500000)⟩, ⟨237, true, (328039/1000000)⟩, ⟨235, true, (390727/1000000)⟩, ⟨48, true, (340579/1000000)⟩, ⟨25, true, (210447/500000)⟩, ⟨135, true, (706051/1000000)⟩, ⟨249, true, (706283/1000000)⟩, ⟨58, true, (92773/125000)⟩, ⟨35, true, (706051/1000000)⟩, ⟨148, true, (7283/31250)⟩, ⟨167, true, (30993/200000)⟩, ⟨367, true, (106201/1000000)⟩, ⟨137, true, (377941/1000000)⟩, ⟨378, true, (151343/1000000)⟩, ⟨78, true, (198179/500000)⟩, ⟨469, true, (359759/1000000)⟩, ⟨78, false, (609691/1000000)⟩, ⟨56, false, (531551/1000000)⟩, ⟨478, true, (147023/1000000)⟩, ⟨357, true, (30597/200000)⟩, ⟨568, true, (31493/125000)⟩, ⟨179, true, (124473/1000000)⟩, ⟨157, true, (12207/125000)⟩, ⟨169, true, (204003/1000000)⟩, ⟨135, false, (435313/500000)⟩, ⟨134, false, (71637/100000)⟩, ⟨59, true, (35097/250000)⟩, ⟨89, true, (129917/250000)⟩, ⟨18, true, (323271/1000000)⟩, ⟨568, false, (455489/1000000)⟩, ⟨56, true, (164003/500000)⟩, ⟨45, true, (327263/1000000)⟩, ⟨356, true, (168889/1000000)⟩, ⟨38, true, (107843/1000000)⟩, ⟨345, true, (64687/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 48, 50, 53, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [21, 56, 51], ⟨489, true, (333023/1000000)⟩⟩, ⟨.polynomial 70, [26, 55, 14], ⟨156, true, (345621/1000000)⟩⟩, ⟨.polynomial 3, [75, 12, 9, 38, 52], ⟨28, true, (26107/200000)⟩⟩, ⟨.polynomial 5, [13, 72, 32, 34, 50], ⟨15, true, (130527/1000000)⟩⟩, ⟨.polynomial 9, [41, 42, 66, 12, 32], ⟨358, true, (146033/1000000)⟩⟩, ⟨.polynomial 89, [16, 63, 39, 0, 53], ⟨345, true, (809/6250)⟩⟩, ⟨.polynomial 73, [2, 28, 76, 14, 56], ⟨157, true, (97697/1000000)⟩⟩, ⟨.polynomial 90, [18, 61, 77, 42, 27], ⟨357, true, (153079/1000000)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (153079/1000000)⟩, ⟨157, true, (97697/1000000)⟩, ⟨345, true, (809/6250)⟩, ⟨358, true, (146033/1000000)⟩, ⟨15, true, (130527/1000000)⟩, ⟨28, true, (26107/200000)⟩, ⟨156, true, (345621/1000000)⟩, ⟨489, true, (333023/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 91, [78, 31, 18, 62, 28], ⟨578, true, (43483/250000)⟩⟩, ⟨.polynomial 96, [42, 48, 77, 44, 41], ⟨36, true, (14669/125000)⟩⟩, ⟨.polynomial 75, [43, 62, 78, 8, 42], ⟨16, true, (68769/500000)⟩⟩, ⟨.polynomial 77, [8, 6, 21, 78, 57], ⟨38, true, (107907/1000000)⟩⟩, ⟨.polynomial 78, [67, 2, 13, 45, 14, 1, 39], ⟨69, true, (109721/500000)⟩⟩, ⟨.polynomial 79, [67, 1, 27, 23, 5, 81, 32], ⟨356, true, (169089/1000000)⟩⟩, ⟨.polynomial 92, [87, 12, 19, 3, 21, 75, 64], ⟨126, true, (71321/500000)⟩⟩, ⟨.polynomial 93, [88, 38, 20, 83, 22, 54, 65], ⟨268, true, (2469/20000)⟩⟩]
def state76 : List Endpoint := [⟨268, true, (2469/20000)⟩, ⟨126, true, (71321/500000)⟩, ⟨356, true, (169089/1000000)⟩, ⟨69, true, (109721/500000)⟩, ⟨38, true, (107907/1000000)⟩, ⟨16, true, (68769/500000)⟩, ⟨36, true, (14669/125000)⟩, ⟨578, true, (43483/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [28, 76, 54, 34, 78, 42, 44], ⟨689, true, (207939/1000000)⟩⟩, ⟨.polynomial 31, [25, 68, 55, 70, 12, 41, 59], ⟨379, true, (16711/125000)⟩⟩, ⟨.polynomial 32, [51, 69, 72, 48, 88, 1, 59], ⟨67, true, (17781/125000)⟩⟩, ⟨.polynomial 84, [9, 0, 33], ⟨37, true, (365801/1000000)⟩⟩, ⟨.polynomial 35, [90, 1, 74], ⟨56, true, (41031/125000)⟩⟩, ⟨.polynomial 85, [0, 69, 89], ⟨568, false, (455247/1000000)⟩⟩, ⟨.polynomial 94, [90, 9, 5], ⟨89, true, (520381/1000000)⟩⟩, ⟨.polynomial 87, [82, 80, 16], ⟨145, true, (283697/1000000)⟩⟩]
def state77 : List Endpoint := [⟨145, true, (283697/1000000)⟩, ⟨89, true, (520381/1000000)⟩, ⟨568, false, (455247/1000000)⟩, ⟨56, true, (41031/125000)⟩, ⟨37, true, (365801/1000000)⟩, ⟨67, true, (17781/125000)⟩, ⟨379, true, (16711/125000)⟩, ⟨689, true, (207939/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 46, [17, 78, 37], ⟨156, true, (172831/500000)⟩⟩, ⟨.polynomial 52, [1], ⟨134, false, (716303/1000000)⟩⟩, ⟨.polynomial 53, [20], ⟨135, false, (5441/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 13, 6, 17, 96, 28, 82], ⟨169, true, (204227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 20, 98, 8, 24, 36], ⟨157, true, (97711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 21, 99, 9, 98, 30, 84], ⟨179, true, (124513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [70, 44, 11, 20, 40, 25, 21], ⟨568, true, (126057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 91, 18, 21, 37, 93, 30], ⟨468, true, (30941/200000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (30941/200000)⟩, ⟨568, true, (126057/500000)⟩, ⟨179, true, (124513/1000000)⟩, ⟨157, true, (97711/1000000)⟩, ⟨169, true, (204227/1000000)⟩, ⟨135, false, (5441/6250)⟩, ⟨134, false, (716303/1000000)⟩, ⟨156, true, (172831/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨468, true, (30941/200000)⟩, ⟨568, true, (126057/500000)⟩, ⟨179, true, (124513/1000000)⟩, ⟨157, true, (97711/1000000)⟩, ⟨169, true, (204227/1000000)⟩, ⟨135, false, (5441/6250)⟩, ⟨134, false, (716303/1000000)⟩, ⟨156, true, (172831/500000)⟩, ⟨89, true, (520381/1000000)⟩, ⟨568, false, (455247/1000000)⟩, ⟨56, true, (41031/125000)⟩, ⟨67, true, (17781/125000)⟩, ⟨379, true, (16711/125000)⟩, ⟨268, true, (2469/20000)⟩, ⟨126, true, (71321/500000)⟩, ⟨356, true, (169089/1000000)⟩, ⟨69, true, (109721/500000)⟩, ⟨38, true, (107907/1000000)⟩, ⟨36, true, (14669/125000)⟩, ⟨345, true, (809/6250)⟩, ⟨489, true, (333023/1000000)⟩, ⟨149, true, (310473/1000000)⟩, ⟨247, true, (156903/500000)⟩, ⟨237, true, (328039/1000000)⟩, ⟨48, true, (340579/1000000)⟩, ⟨25, true, (210447/500000)⟩, ⟨249, true, (706283/1000000)⟩, ⟨58, true, (92773/125000)⟩, ⟨35, true, (706051/1000000)⟩, ⟨137, true, (377941/1000000)⟩, ⟨378, true, (151343/1000000)⟩, ⟨78, true, (198179/500000)⟩, ⟨56, false, (531551/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨149, false, (554629072097/1000000000000)⟩, ⟨138, false, (138326649844099/251000000000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52266557863/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 26, 31, 32, 35, 36, 38, 39, 41, 42, 43, 47, 48, 49, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [43, 52, 16, 18, 31, 30, 45], ⟨678, true, (71219/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [33, 49, 12, 62, 29, 16], ⟨357, true, (76557/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 50, 13, 63, 26, 53, 2], ⟨478, true, (18389/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [35, 51, 14, 64, 30, 4], ⟨578, true, (86981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [46, 5, 64, 14, 46], ⟨56, false, (531381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [47, 1, 36, 66, 47], ⟨78, false, (609533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 66, 17, 70, 29, 65], ⟨236, true, (128861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 53, 20, 21, 29, 57, 4], ⟨467, true, (2557/20000)⟩⟩]
def state79 : List Endpoint := [⟨467, true, (2557/20000)⟩, ⟨236, true, (128861/1000000)⟩, ⟨78, false, (609533/1000000)⟩, ⟨56, false, (531381/1000000)⟩, ⟨578, true, (86981/500000)⟩, ⟨478, true, (18389/125000)⟩, ⟨357, true, (76557/500000)⟩, ⟨678, true, (71219/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [48, 54, 21, 22, 34, 29, 28], ⟨469, true, (179923/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 12, 38, 7, 73, 34, 72], ⟨27, true, (4707/20000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [49, 56, 44, 63, 22, 12, 55], ⟨679, true, (53223/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 56, 58, 7, 26, 45, 63], ⟨367, true, (26557/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 57, 59, 8, 19, 58, 16], ⟨167, true, (155083/1000000)⟩⟩, ⟨.polynomial 95, [33, 51], ⟨148, true, (233161/1000000)⟩⟩, ⟨.polynomial 54, [2, 62], ⟨35, true, (353039/500000)⟩⟩, ⟨.polynomial 55, [63, 14], ⟨58, true, (46393/62500)⟩⟩]
def state80 : List Endpoint := [⟨58, true, (46393/62500)⟩, ⟨35, true, (353039/500000)⟩, ⟨148, true, (233161/1000000)⟩, ⟨167, true, (155083/1000000)⟩, ⟨367, true, (26557/250000)⟩, ⟨679, true, (53223/500000)⟩, ⟨27, true, (4707/20000)⟩, ⟨469, true, (179923/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 56, [71, 5], ⟨249, true, (88287/125000)⟩⟩, ⟨.polynomial 57, [5, 65], ⟨135, true, (353039/500000)⟩⟩, ⟨.polynomial 0, [8, 79, 74], ⟨25, true, (8427/20000)⟩⟩, ⟨.polynomial 58, [81, 79, 19], ⟨48, true, (68141/200000)⟩⟩, ⟨.polynomial 62, [13, 77, 35], ⟨235, true, (7819/20000)⟩⟩, ⟨.polynomial 64, [79, 76, 13], ⟨247, true, (6277/20000)⟩⟩, ⟨.polynomial 68, [72, 71, 24], ⟨149, true, (310513/1000000)⟩⟩, ⟨.polynomial 69, [20, 72, 68], ⟨489, true, (41639/125000)⟩⟩]
def state81 : List Endpoint := [⟨489, true, (41639/125000)⟩, ⟨149, true, (310513/1000000)⟩, ⟨247, true, (6277/20000)⟩, ⟨235, true, (7819/20000)⟩, ⟨48, true, (68141/200000)⟩, ⟨25, true, (8427/20000)⟩, ⟨135, true, (353039/500000)⟩, ⟨249, true, (88287/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨489, true, (41639/125000)⟩, ⟨149, true, (310513/1000000)⟩, ⟨247, true, (6277/20000)⟩, ⟨235, true, (7819/20000)⟩, ⟨48, true, (68141/200000)⟩, ⟨25, true, (8427/20000)⟩, ⟨135, true, (353039/500000)⟩, ⟨249, true, (88287/125000)⟩, ⟨58, true, (46393/62500)⟩, ⟨35, true, (353039/500000)⟩, ⟨148, true, (233161/1000000)⟩, ⟨167, true, (155083/1000000)⟩, ⟨367, true, (26557/250000)⟩, ⟨469, true, (179923/500000)⟩, ⟨236, true, (128861/1000000)⟩, ⟨78, false, (609533/1000000)⟩, ⟨56, false, (531381/1000000)⟩, ⟨568, true, (126057/500000)⟩, ⟨179, true, (124513/1000000)⟩, ⟨157, true, (97711/1000000)⟩, ⟨169, true, (204227/1000000)⟩, ⟨134, false, (716303/1000000)⟩, ⟨89, true, (520381/1000000)⟩, ⟨568, false, (455247/1000000)⟩, ⟨56, true, (41031/125000)⟩, ⟨356, true, (169089/1000000)⟩, ⟨38, true, (107907/1000000)⟩, ⟨345, true, (809/6250)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (43479832303/63001000000)⟩, ⟨158, false, (13176244577/15750250000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨258, false, (51428155113/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 25, 26, 27, 28, 30, 32, 33, 34, 39, 41, 43, 57, 58, 59, 60, 61, 64, 65, 68, 69, 70, 71, 72, 76, 77, 78, 80, 81, 83, 84, 85, 88] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 70, [19, 39, 11], ⟨156, true, (172897/500000)⟩⟩, ⟨.polynomial 3, [49, 9, 6, 27, 36], ⟨28, true, (130633/1000000)⟩⟩, ⟨.polynomial 9, [29, 30, 44, 8, 23], ⟨358, true, (73039/500000)⟩⟩, ⟨.polynomial 90, [12, 42, 50, 28, 19], ⟨357, true, (153167/1000000)⟩⟩, ⟨.polynomial 91, [51, 21, 12, 43, 20], ⟨578, true, (34807/200000)⟩⟩, ⟨.polynomial 96, [29, 34, 51, 30, 28], ⟨36, true, (29379/250000)⟩⟩, ⟨.polynomial 75, [30, 43, 52, 5, 29], ⟨16, true, (4303/31250)⟩⟩, ⟨.polynomial 77, [5, 4, 15, 52, 41], ⟨38, true, (107943/1000000)⟩⟩]
def state82 : List Endpoint := [⟨38, true, (107943/1000000)⟩, ⟨16, true, (4303/31250)⟩, ⟨36, true, (29379/250000)⟩, ⟨578, true, (34807/200000)⟩, ⟨357, true, (153167/1000000)⟩, ⟨358, true, (73039/500000)⟩, ⟨28, true, (130633/1000000)⟩, ⟨156, true, (172897/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 79, [47, 0, 20, 16, 4, 54, 23], ⟨356, true, (169203/1000000)⟩⟩, ⟨.polynomial 92, [57, 8, 12, 2, 14, 50, 44], ⟨126, true, (28563/200000)⟩⟩, ⟨.polynomial 93, [58, 27, 13, 56, 15, 39, 45], ⟨268, true, (3861/31250)⟩⟩, ⟨.polynomial 83, [21, 51, 39, 24, 53, 31, 32], ⟨689, true, (104019/500000)⟩⟩, ⟨.polynomial 31, [18, 48, 40, 50, 9, 30, 44], ⟨379, true, (16713/125000)⟩⟩, ⟨.polynomial 32, [37, 49, 52, 35, 60, 1, 44], ⟨67, true, (14239/100000)⟩⟩, ⟨.polynomial 37, [7, 60, 51], ⟨18, true, (20231/62500)⟩⟩, ⟨.polynomial 39, [29, 59, 6], ⟨235, true, (48883/125000)⟩⟩]
def state83 : List Endpoint := [⟨235, true, (48883/125000)⟩, ⟨18, true, (20231/62500)⟩, ⟨67, true, (14239/100000)⟩, ⟨379, true, (16713/125000)⟩, ⟨689, true, (104019/500000)⟩, ⟨268, true, (3861/31250)⟩, ⟨126, true, (28563/200000)⟩, ⟨356, true, (169203/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨235, true, (48883/125000)⟩, ⟨18, true, (20231/62500)⟩, ⟨67, true, (14239/100000)⟩, ⟨379, true, (16713/125000)⟩, ⟨268, true, (3861/31250)⟩, ⟨126, true, (28563/200000)⟩, ⟨36, true, (29379/250000)⟩, ⟨578, true, (34807/200000)⟩, ⟨357, true, (153167/1000000)⟩, ⟨358, true, (73039/500000)⟩, ⟨489, true, (41639/125000)⟩, ⟨149, true, (310513/1000000)⟩, ⟨247, true, (6277/20000)⟩, ⟨48, true, (68141/200000)⟩, ⟨249, true, (88287/125000)⟩, ⟨58, true, (46393/62500)⟩, ⟨367, true, (26557/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨128, false, (51075006647/63001000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 5, 6, 10, 11, 12, 13, 16, 17, 18, 20, 23, 24, 28, 46, 49, 53, 54, 59] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 42, [8, 3, 20], ⟨359, true, (379871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [18, 17, 3, 7, 16, 10, 8], ⟨568, true, (252213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [20, 21, 6, 7, 16, 13, 12], ⟨469, true, (44987/125000)⟩⟩]
def state84 : List Endpoint := [⟨469, true, (44987/125000)⟩, ⟨568, true, (252213/1000000)⟩, ⟨359, true, (379871/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-68141/200000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-46393/62500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-20231/62500),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-48883/125000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-88287/125000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-379871/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310513/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-6277/20000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-44987/125000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-252213/1000000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (68141/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((68141/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (46393/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((46393/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (20231/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((20231/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (48883/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((48883/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (88287/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((88287/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (379871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((379871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (310513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (6277/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((6277/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (44987/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((44987/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (252213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((252213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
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

def terminalBox : Box := [((31/251),(552799/1000000)), ((31/251),(485431/1000000)), ((122193/200000),(220/251)), ((444553/1000000),(220/251)), ((122193/200000),(220/251)), ((447201/1000000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((274013/500000),(841123/1000000)), ((818457/1000000),1), ((31/251),(343169/1000000)), ((31/251),(31039/62500)), ((378199/500000),1)]

def box0 : Box := [((31/251),(552799/1000000)), ((31/251),(485431/1000000)), ((610827/1000000),(220/251)), ((88869/200000),(220/251)), ((610827/1000000),(220/251)), ((447201/1000000),(220/251)), ((41309/125000),(349731/500000)), ((43301/200000),(56183/100000)), ((498021/1000000),(18037/25000)), ((109317/200000),(841123/1000000)), ((818397/1000000),1), ((31/251),(171609/500000)), ((31/251),(31039/62500)), ((75611/100000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(88869/200000)⟩, ⟨1,10,true,(818397/1000000)⟩, ⟨1,11,false,(171609/500000)⟩, ⟨2,0,false,(552799/1000000)⟩, ⟨2,5,true,(447201/1000000)⟩, ⟨3,1,false,(485431/1000000)⟩, ⟨4,13,true,(75611/100000)⟩, ⟨5,12,false,(31039/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(552799/1000000)), ((31/251),(485431/1000000)), ((122193/200000),(220/251)), ((444553/1000000),(220/251)), ((122193/200000),(220/251)), ((447201/1000000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((547937/1000000),(841123/1000000)), ((818397/1000000),1), ((31/251),(171609/500000)), ((31/251),(31039/62500)), ((151259/200000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(151259/200000)⟩, ⟨7,9,true,(547937/1000000)⟩, ⟨8,7,false,(140057/250000)⟩, ⟨9,6,false,(87393/125000)⟩, ⟨10,4,true,(122193/200000)⟩, ⟨10,8,false,(180341/250000)⟩, ⟨11,2,true,(122193/200000)⟩, ⟨0,3,true,(444553/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨1,10,true,(818457/1000000)⟩, ⟨1,11,false,(343169/1000000)⟩, ⟨6,13,true,(378199/500000)⟩, ⟨7,9,true,(274013/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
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
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(498021/1000000),false⟩)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmmpmmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmpmh
