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

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmpml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpml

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

def splitBox : Box := [((31/251),(555421/1000000)), ((31/251),(251557/500000)), ((248443/500000),(220/251)), ((23343/55000),(220/251)), ((233003/500000),(220/251)), ((444579/1000000),(220/251)), ((145329/500000),(35161/50000)), ((43301/200000),(56949/100000)), ((6639/25000),(498021/1000000)), ((522851/1000000),(220/251)), ((1419/2000),1), ((31/251),(6439/12500)), ((31/251),(505687/1000000)), ((372393/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-746412444769/6275000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((546691661/25000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40955563/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1939971916093/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6882294080757/125500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13621536873993/125500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((201275774223/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-252507/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (37799378753695159/63001000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26157365017/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (7651668396969/12550000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52721730801/63001000000)⟩, ⟨28, false, (6908067/12550000)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨134, true, (107153949/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,7) false (37799378753695159/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((37799378753695159/63001000000000000))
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
    cap_seed hs (3,4,9) true (26157365017/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26157365017/31500500000))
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
    cap_seed hs (2,7,9) true (94003271/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((94003271/251000000))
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
    cap_seed hs (2,1,7) false (110116755547403/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((110116755547403/251000000000000))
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
    cap_seed hs (0,2,7) true (110527197/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((110527197/251000000))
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (3108969600047/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-3108969600047/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(1,[678]), (-1,[689]), (1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 39], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [24, 92, 85], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [65, 53, 46], ⟨349, true, (205603/500000)⟩⟩, ⟨.polynomial 3, [103, 95, 101, 100, 34], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [104, 93, 103, 100, 31], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [102, 89, 101, 96, 28], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [95, 92, 94, 93, 27], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [87, 81, 86, 82, 19], ⟨234, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (205603/500000)⟩, ⟨568, false, (100899/200000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 78, 82, 81, 26], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [109, 69, 106, 89, 29], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [75, 66, 72, 71, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [74, 67, 73, 68, 22], ⟨378, true, (101289/1000000)⟩⟩, ⟨.polynomial 12, [74, 67, 9, 68, 23], ⟨389, true, (32099/200000)⟩⟩, ⟨.polynomial 13, [5, 56, 87, 75, 23], ⟨248, true, (112413/1000000)⟩⟩, ⟨.polynomial 14, [78, 57, 76, 59, 24], ⟨148, true, (43671/250000)⟩⟩, ⟨.polynomial 15, [112, 87, 105, 98, 46], ⟨357, true, (131143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (43671/250000)⟩, ⟨248, true, (112413/1000000)⟩, ⟨389, true, (32099/200000)⟩, ⟨378, true, (101289/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [106, 87, 105, 88, 47], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 17, [10, 53, 106, 57, 19], ⟨59, true, (22309/200000)⟩⟩, ⟨.polynomial 18, [14, 58, 104, 79, 24], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 19, [106, 64, 105, 4, 19], ⟨14, true, (136357/1000000)⟩⟩, ⟨.polynomial 20, [111, 55, 104, 62, 18], ⟨16, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [97, 54, 88, 65, 34], ⟨478, true, (138563/1000000)⟩⟩, ⟨.polynomial 22, [96, 55, 88, 66, 25], ⟨279, true, (130037/1000000)⟩⟩, ⟨.polynomial 23, [101, 113, 69, 122, 99, 4, 48], ⟨127, true, (139761/1000000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (139761/1000000)⟩, ⟨279, true, (130037/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨14, true, (136357/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨59, true, (22309/200000)⟩, ⟨578, true, (131143/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 6, 11, 115, 76, 113, 51], ⟨689, true, (136559/1000000)⟩⟩, ⟨.polynomial 25, [13, 7, 58, 122, 12, 115, 48], ⟨379, true, (25889/250000)⟩⟩, ⟨.polynomial 26, [66, 16, 81, 115, 85, 113, 35], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 27, [65, 17, 79, 116, 86, 111, 48], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 28, [119, 83, 66, 24, 10, 86, 37], ⟨69, true, (134409/1000000)⟩⟩, ⟨.polynomial 29, [15, 81, 72, 111, 103, 82, 41], ⟨346, true, (115167/1000000)⟩⟩, ⟨.polynomial 30, [124, 17, 114, 27, 123, 82, 56], ⟨468, true, (95239/1000000)⟩⟩, ⟨.polynomial 31, [122, 18, 115, 90, 120, 83, 57], ⟨568, true, (32567/200000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (32567/200000)⟩, ⟨468, true, (95239/1000000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨69, true, (134409/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨379, true, (25889/250000)⟩, ⟨689, true, (136559/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [109, 6, 101, 29, 108, 84, 51], ⟨467, true, (19607/200000)⟩⟩, ⟨.polynomial 33, [132, 79, 105, 13, 123, 111, 38], ⟨27, true, (68951/500000)⟩⟩, ⟨.polynomial 34, [15, 12, 121, 83, 123, 80, 36], ⟨47, true, (125987/1000000)⟩⟩, ⟨.polynomial 35, [130, 70, 83, 14, 128, 77, 58], ⟨146, true, (64663/500000)⟩⟩, ⟨.polynomial 36, [8, 122, 127, 91, 30, 76, 63], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 37, [26, 122, 126, 91, 27, 76, 64], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 38, [99, 71, 94, 75, 27, 72, 40], ⟨379, true, (30171/250000)⟩⟩, ⟨.polynomial 39, [130, 72, 78, 12, 129, 14, 40], ⟨67, true, (6183/62500)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (6183/62500)⟩, ⟨379, true, (30171/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (125987/1000000)⟩, ⟨27, true, (68951/500000)⟩, ⟨467, true, (19607/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (6183/62500)⟩, ⟨379, true, (30171/250000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (125987/1000000)⟩, ⟨27, true, (68951/500000)⟩, ⟨467, true, (19607/200000)⟩, ⟨568, true, (32567/200000)⟩, ⟨468, true, (95239/1000000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨69, true, (134409/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨689, true, (136559/1000000)⟩, ⟨127, true, (139761/1000000)⟩, ⟨279, true, (130037/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨14, true, (136357/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (37799378753695159/63001000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (7651668396969/12550000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52721730801/63001000000)⟩, ⟨28, false, (6908067/12550000)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 29, 30, 31, 34, 35, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 94, 96, 97, 98, 101, 102, 103, 105, 108, 109, 112, 113, 114, 117, 118, 120, 121, 122, 124, 126, 129, 130, 134, 137, 138, 140] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 95, 84], ⟨25, true, (161951/500000)⟩⟩, ⟨.polynomial 41, [6, 96, 72], ⟨45, true, (311987/1000000)⟩⟩, ⟨.polynomial 42, [98, 94, 11], ⟨48, true, (281239/1000000)⟩⟩, ⟨.polynomial 43, [98, 3, 65], ⟨56, true, (4452/15625)⟩⟩, ⟨.polynomial 44, [99, 52, 24], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 45, [22, 97, 64], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 46, [6, 98, 8], ⟨78, true, (143931/500000)⟩⟩, ⟨.polynomial 47, [98, 92, 19], ⟨235, true, (320179/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨78, true, (143931/500000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (4452/15625)⟩, ⟨48, true, (281239/1000000)⟩, ⟨45, true, (311987/1000000)⟩, ⟨25, true, (161951/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [95, 91, 15], ⟨247, true, (56807/200000)⟩⟩, ⟨.polynomial 49, [93, 23, 73], ⟨125, true, (325761/1000000)⟩⟩, ⟨.polynomial 50, [95, 92, 18], ⟨258, true, (69767/200000)⟩⟩, ⟨.polynomial 51, [95, 26, 71], ⟨259, true, (316037/1000000)⟩⟩, ⟨.polynomial 52, [95, 94, 14], ⟨278, true, (140967/500000)⟩⟩, ⟨.polynomial 53, [93, 14, 79], ⟨349, true, (43889/100000)⟩⟩, ⟨.polynomial 54, [35, 15, 74], ⟨359, true, (344827/1000000)⟩⟩, ⟨.polynomial 55, [92, 88, 18], ⟨139, true, (3/10)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (3/10)⟩, ⟨359, true, (344827/1000000)⟩, ⟨349, true, (43889/100000)⟩, ⟨278, true, (140967/500000)⟩, ⟨259, true, (316037/1000000)⟩, ⟨258, true, (69767/200000)⟩, ⟨125, true, (325761/1000000)⟩, ⟨247, true, (56807/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [32, 82, 74], ⟨489, true, (324563/1000000)⟩⟩, ⟨.polynomial 57, [78, 66], ⟨59, true, (112719/1000000)⟩⟩, ⟨.polynomial 58, [12, 13], ⟨17, true, (104659/1000000)⟩⟩, ⟨.polynomial 59, [94, 54], ⟨378, true, (14421/125000)⟩⟩, ⟨.polynomial 60, [92], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 61, [99], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [78, 106, 117, 28, 121, 74], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [79, 107, 118, 29, 49, 71], ⟨78, false, (626307/1000000)⟩⟩]
def state7 : List Endpoint := [⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (14421/125000)⟩, ⟨17, true, (104659/1000000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨489, true, (324563/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [80, 108, 119, 30, 81, 67], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [81, 109, 120, 31, 79, 66], ⟨278, false, (341757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 110, 121, 32, 123, 18], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [83, 111, 122, 33, 121, 16], ⟨578, true, (35139/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [81, 38, 124, 53, 9, 104, 96], ⟨167, true, (4611/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 41, 25, 54, 122, 13, 92], ⟨169, true, (16029/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 104, 30, 55, 124, 52, 2], ⟨568, true, (10179/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 104, 42, 56, 28, 110, 14], ⟨468, true, (35713/250000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (35713/250000)⟩, ⟨568, true, (10179/50000)⟩, ⟨169, true, (16029/100000)⟩, ⟨167, true, (4611/40000)⟩, ⟨578, true, (35139/250000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 105, 43, 57, 25, 12, 90], ⟨678, true, (59217/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 104, 128, 38, 126, 100, 96], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [82, 3, 126, 30, 53, 28], ⟨16, true, (1646/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [82, 94, 127, 0, 33, 107, 105], ⟨456, true, (143019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [83, 95, 128, 1, 41, 104, 52], ⟨467, true, (12931/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 4, 129, 37, 136, 127, 126], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [82, 111, 62, 0, 25, 18, 96], ⟨678, true, (12023/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [82, 3, 124, 126, 127, 29], ⟨126, true, (102461/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (102461/1000000)⟩, ⟨678, true, (12023/100000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨467, true, (12931/125000)⟩, ⟨456, true, (143019/1000000)⟩, ⟨16, true, (1646/15625)⟩, ⟨179, true, (118069/1000000)⟩, ⟨678, true, (59217/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨126, true, (102461/1000000)⟩, ⟨678, true, (12023/100000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨467, true, (12931/125000)⟩, ⟨456, true, (143019/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (35713/250000)⟩, ⟨169, true, (16029/100000)⟩, ⟨167, true, (4611/40000)⟩, ⟨578, true, (35139/250000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (344827/1000000)⟩, ⟨349, true, (43889/100000)⟩, ⟨259, true, (316037/1000000)⟩, ⟨247, true, (56807/200000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (4452/15625)⟩, ⟨48, true, (281239/1000000)⟩, ⟨45, true, (311987/1000000)⟩, ⟨25, true, (161951/500000)⟩, ⟨379, true, (30171/250000)⟩, ⟨146, true, (64663/500000)⟩, ⟨689, true, (136559/1000000)⟩, ⟨478, true, (138563/1000000)⟩, ⟨14, true, (136357/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 28, 31, 34, 36, 37, 38, 39, 41, 44, 53, 56, 58, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134, 135, 136, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [50, 4, 84, 86, 85, 21], ⟨269, true, (27227/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 30, 1, 87, 89, 79, 75], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [14, 5, 84, 88, 47, 69], ⟨679, false, (48669/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [49, 64, 84, 3, 25, 71, 34], ⟨467, true, (119969/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [48, 34, 3, 85, 98, 27, 94], ⟨16, true, (6171/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 70, 80, 15, 100, 32, 99], ⟨27, true, (166499/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [48, 67, 4, 82, 34, 11, 66], ⟨679, true, (100827/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 14, 80, 83, 84, 26], ⟨356, true, (28003/200000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (28003/200000)⟩, ⟨679, true, (100827/1000000)⟩, ⟨27, true, (166499/1000000)⟩, ⟨16, true, (6171/50000)⟩, ⟨467, true, (119969/1000000)⟩, ⟨679, false, (48669/200000)⟩, ⟨368, true, (22547/200000)⟩, ⟨269, true, (27227/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [49, 15, 81, 84, 51, 72], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 74, 77, 80, 102, 33, 4], ⟨67, true, (64541/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 75, 78, 81, 35, 101, 33], ⟨78, true, (174729/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [49, 71, 78, 42, 43, 34, 101], ⟨17, true, (12497/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 20, 75, 77, 45, 86, 10], ⟨378, true, (2147/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 73, 75, 22, 90, 87, 31], ⟨137, true, (339081/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 74, 76, 23, 6, 12, 87], ⟨367, true, (101977/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [51, 75, 77, 24, 81, 76, 22], ⟨167, true, (32923/250000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (32923/250000)⟩, ⟨367, true, (101977/1000000)⟩, ⟨137, true, (339081/1000000)⟩, ⟨378, true, (2147/15625)⟩, ⟨17, true, (12497/100000)⟩, ⟨78, true, (174729/500000)⟩, ⟨67, true, (64541/500000)⟩, ⟨156, false, (627687/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [1, 79], ⟨35, true, (701827/1000000)⟩⟩, ⟨.polynomial 0, [80, 18], ⟨58, true, (9001/12500)⟩⟩, ⟨.polynomial 63, [100, 11], ⟨249, true, (700677/1000000)⟩⟩, ⟨.polynomial 64, [4, 82], ⟨135, true, (701827/1000000)⟩⟩, ⟨.polynomial 65, [14, 112, 103], ⟨25, true, (352499/1000000)⟩⟩, ⟨.polynomial 66, [114, 110, 27], ⟨48, true, (82213/250000)⟩⟩, ⟨.polynomial 67, [114, 12, 85], ⟨56, true, (157541/500000)⟩⟩, ⟨.polynomial 1, [77, 0, 112], ⟨568, false, (468413/1000000)⟩⟩]
def state12 : List Endpoint := [⟨568, false, (468413/1000000)⟩, ⟨56, true, (157541/500000)⟩, ⟨48, true, (82213/250000)⟩, ⟨25, true, (352499/1000000)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (9001/12500)⟩, ⟨35, true, (701827/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [19, 113, 85], ⟨18, true, (15471/50000)⟩⟩, ⟨.polynomial 69, [27, 109, 17], ⟨235, true, (176817/500000)⟩⟩, ⟨.polynomial 70, [28, 108, 11], ⟨237, true, (78899/250000)⟩⟩, ⟨.polynomial 71, [113, 109, 23], ⟨247, true, (305969/1000000)⟩⟩, ⟨.polynomial 72, [110, 109, 29], ⟨278, true, (30623/100000)⟩⟩, ⟨.polynomial 73, [39, 57, 91], ⟨359, true, (350377/1000000)⟩⟩, ⟨.polynomial 74, [106, 28, 91], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 75, [107, 104, 38], ⟨139, true, (34629/100000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (34629/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350377/1000000)⟩, ⟨278, true, (30623/100000)⟩, ⟨247, true, (305969/1000000)⟩, ⟨237, true, (78899/250000)⟩, ⟨235, true, (176817/500000)⟩, ⟨18, true, (15471/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨139, true, (34629/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350377/1000000)⟩, ⟨278, true, (30623/100000)⟩, ⟨247, true, (305969/1000000)⟩, ⟨237, true, (78899/250000)⟩, ⟨235, true, (176817/500000)⟩, ⟨18, true, (15471/50000)⟩, ⟨568, false, (468413/1000000)⟩, ⟨56, true, (157541/500000)⟩, ⟨48, true, (82213/250000)⟩, ⟨25, true, (352499/1000000)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (9001/12500)⟩, ⟨35, true, (701827/1000000)⟩, ⟨167, true, (32923/250000)⟩, ⟨367, true, (101977/1000000)⟩, ⟨137, true, (339081/1000000)⟩, ⟨378, true, (2147/15625)⟩, ⟨17, true, (12497/100000)⟩, ⟨78, true, (174729/500000)⟩, ⟨67, true, (64541/500000)⟩, ⟨27, true, (166499/1000000)⟩, ⟨679, false, (48669/200000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨578, true, (35139/250000)⟩, ⟨278, false, (341757/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (112719/1000000)⟩, ⟨349, true, (43889/100000)⟩, ⟨45, true, (311987/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 29, 34, 37, 41, 43, 44, 45, 46, 47, 48, 49, 52, 58, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [68, 67, 26], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 77, [67, 65, 17], ⟨156, true, (79423/250000)⟩⟩, ⟨.polynomial 78, [29, 65, 63], ⟨589, true, (81639/250000)⟩⟩, ⟨.polynomial 4, [92, 17, 14, 41, 61], ⟨28, true, (57747/500000)⟩⟩, ⟨.polynomial 5, [19, 88, 42, 13, 59], ⟨36, true, (3419/31250)⟩⟩, ⟨.polynomial 6, [19, 90, 39, 12, 58], ⟨15, true, (23239/200000)⟩⟩, ⟨.polynomial 9, [95, 43, 21, 89, 58], ⟨38, true, (100631/1000000)⟩⟩, ⟨.polynomial 10, [84, 8, 82, 19, 40], ⟨358, true, (141699/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨15, true, (23239/200000)⟩, ⟨36, true, (3419/31250)⟩, ⟨28, true, (57747/500000)⟩, ⟨589, true, (81639/250000)⟩, ⟨156, true, (79423/250000)⟩, ⟨149, true, (304069/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [83, 8, 43, 9, 41], ⟨389, true, (113257/500000)⟩⟩, ⟨.polynomial 15, [24, 88, 95, 15, 69], ⟨357, true, (142257/1000000)⟩⟩, ⟨.polynomial 79, [4, 0, 96, 22, 68], ⟨157, true, (3733/40000)⟩⟩, ⟨.polynomial 17, [5, 8, 25, 76, 52], ⟨59, true, (62683/500000)⟩⟩, ⟨.polynomial 80, [24, 82, 4, 84, 53], ⟨345, true, (125237/1000000)⟩⟩, ⟨.polynomial 20, [22, 75, 97, 11, 21], ⟨16, true, (1963/15625)⟩⟩, ⟨.polynomial 21, [18, 75, 17, 81, 61], ⟨478, true, (152021/1000000)⟩⟩, ⟨.polynomial 81, [80, 10, 15, 24, 17, 1, 60], ⟨69, true, (93157/500000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (93157/500000)⟩, ⟨478, true, (152021/1000000)⟩, ⟨16, true, (1963/15625)⟩, ⟨345, true, (125237/1000000)⟩, ⟨59, true, (62683/500000)⟩, ⟨157, true, (3733/40000)⟩, ⟨357, true, (142257/1000000)⟩, ⟨389, true, (113257/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [80, 9, 33, 30, 6, 100, 46], ⟨356, true, (153311/1000000)⟩⟩, ⟨.polynomial 83, [87, 42, 9, 98, 92, 97, 49], ⟨268, true, (26997/250000)⟩⟩, ⟨.polynomial 84, [27, 37, 102, 8, 32, 35, 49], ⟨568, true, (207039/1000000)⟩⟩, ⟨.polynomial 34, [13, 4, 26, 90, 33, 87, 60], ⟨47, true, (67759/500000)⟩⟩, ⟨.polynomial 85, [109, 18, 26, 6, 31, 94, 78], ⟨126, true, (60899/500000)⟩⟩, ⟨.polynomial 35, [57, 83, 91, 7, 31, 19, 76], ⟨146, true, (41407/250000)⟩⟩, ⟨.polynomial 86, [16, 83, 29, 85, 36, 48, 63], ⟨79, true, (29779/200000)⟩⟩, ⟨.polynomial 38, [35, 84, 24, 86, 15, 49, 64], ⟨379, true, (131187/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (131187/1000000)⟩, ⟨79, true, (29779/200000)⟩, ⟨146, true, (41407/250000)⟩, ⟨126, true, (60899/500000)⟩, ⟨47, true, (67759/500000)⟩, ⟨568, true, (207039/1000000)⟩, ⟨268, true, (26997/250000)⟩, ⟨356, true, (153311/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [19, 46, 41], ⟨37, true, (340467/1000000)⟩⟩, ⟨.polynomial 41, [5, 111, 96], ⟨45, true, (160759/500000)⟩⟩, ⟨.polynomial 88, [81, 110, 7], ⟨56, false, (72057/125000)⟩⟩, ⟨.polynomial 45, [13, 111, 89], ⟨18, true, (19477/62500)⟩⟩, ⟨.polynomial 47, [53, 108, 11], ⟨235, true, (36693/100000)⟩⟩, ⟨.polynomial 50, [109, 11, 10], ⟨258, true, (408027/1000000)⟩⟩, ⟨.polynomial 53, [106, 6, 97], ⟨349, true, (449393/1000000)⟩⟩, ⟨.polynomial 89, [102, 99, 20], ⟨145, true, (11173/40000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (11173/40000)⟩, ⟨349, true, (449393/1000000)⟩, ⟨258, true, (408027/1000000)⟩, ⟨235, true, (36693/100000)⟩, ⟨18, true, (19477/62500)⟩, ⟨56, false, (72057/125000)⟩, ⟨45, true, (160759/500000)⟩, ⟨37, true, (340467/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [17, 99, 93], ⟨489, true, (338021/1000000)⟩⟩, ⟨.polynomial 90, [22, 97, 49], ⟨156, true, (318017/1000000)⟩⟩, ⟨.polynomial 91, [73, 58, 95], ⟨689, false, (42699/100000)⟩⟩, ⟨.polynomial 92, [40, 64], ⟨234, true, (131421/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (28827/40000)⟩⟩, ⟨.polynomial 61, [24], ⟨135, false, (874763/1000000)⟩⟩, ⟨.polynomial 61, [50], ⟨345, false, (298173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [99, 118, 125, 62, 35, 94], ⟨78, false, (39041/62500)⟩⟩]
def state18 : List Endpoint := [⟨78, false, (39041/62500)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (28827/40000)⟩, ⟨234, true, (131421/1000000)⟩, ⟨689, false, (42699/100000)⟩, ⟨156, true, (318017/1000000)⟩, ⟨489, true, (338021/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [100, 119, 126, 63, 55, 11], ⟨357, true, (144049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [101, 120, 127, 64, 55, 11], ⟨578, true, (152049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [100, 25, 51, 37, 127, 42, 107], ⟨169, true, (46013/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [101, 2, 129, 18, 37, 55], ⟨157, true, (93563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [75, 61, 66, 39, 58, 36, 2], ⟨568, true, (237469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [102, 118, 29, 40, 55, 120, 12], ⟨468, true, (6067/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [103, 119, 30, 41, 67, 65, 107], ⟨678, true, (131671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [103, 118, 133, 27, 132, 46, 112], ⟨179, true, (15181/125000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨678, true, (131671/1000000)⟩, ⟨468, true, (6067/40000)⟩, ⟨568, true, (237469/1000000)⟩, ⟨157, true, (93563/1000000)⟩, ⟨169, true, (46013/250000)⟩, ⟨578, true, (152049/1000000)⟩, ⟨357, true, (144049/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨678, true, (131671/1000000)⟩, ⟨468, true, (6067/40000)⟩, ⟨568, true, (237469/1000000)⟩, ⟨157, true, (93563/1000000)⟩, ⟨169, true, (46013/250000)⟩, ⟨357, true, (144049/1000000)⟩, ⟨78, false, (39041/62500)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (28827/40000)⟩, ⟨234, true, (131421/1000000)⟩, ⟨689, false, (42699/100000)⟩, ⟨156, true, (318017/1000000)⟩, ⟨489, true, (338021/1000000)⟩, ⟨145, true, (11173/40000)⟩, ⟨349, true, (449393/1000000)⟩, ⟨18, true, (19477/62500)⟩, ⟨56, false, (72057/125000)⟩, ⟨45, true, (160759/500000)⟩, ⟨379, true, (131187/1000000)⟩, ⟨79, true, (29779/200000)⟩, ⟨146, true, (41407/250000)⟩, ⟨126, true, (60899/500000)⟩, ⟨47, true, (67759/500000)⟩, ⟨268, true, (26997/250000)⟩, ⟨356, true, (153311/1000000)⟩, ⟨478, true, (152021/1000000)⟩, ⟨16, true, (1963/15625)⟩, ⟨345, true, (125237/1000000)⟩, ⟨59, true, (62683/500000)⟩, ⟨389, true, (113257/500000)⟩, ⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34629/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨247, true, (305969/1000000)⟩, ⟨237, true, (78899/250000)⟩, ⟨56, true, (157541/500000)⟩, ⟨48, true, (82213/250000)⟩, ⟨25, true, (352499/1000000)⟩, ⟨135, true, (701827/1000000)⟩, ⟨249, true, (700677/1000000)⟩, ⟨58, true, (9001/12500)⟩, ⟨137, true, (339081/1000000)⟩, ⟨17, true, (12497/100000)⟩, ⟨67, true, (64541/500000)⟩, ⟨278, false, (341757/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 39, 40, 41, 47, 48, 49, 52, 53, 57, 58, 59, 60, 61, 62, 66, 68, 70, 76, 79, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [18, 72, 47, 91, 44, 3], ⟨578, true, (154481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 4, 90, 40, 65], ⟨56, false, (273013/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 72, 91, 30, 21, 17, 79], ⟨456, true, (36059/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [66, 73, 92, 31, 24, 3, 72], ⟨679, true, (103417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 93, 51, 98, 42, 92], ⟨236, true, (6307/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 27, 28, 91, 93, 86, 41], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [63, 76, 31, 29, 43, 81, 33], ⟨467, true, (2509/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 77, 32, 30, 50, 41, 21], ⟨469, true, (353379/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (353379/1000000)⟩, ⟨467, true, (2509/20000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (6307/50000)⟩, ⟨679, true, (103417/1000000)⟩, ⟨456, true, (36059/250000)⟩, ⟨56, false, (273013/500000)⟩, ⟨578, true, (154481/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [56, 9, 33, 91, 101, 54, 25], ⟨16, true, (63899/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 22, 89, 35, 17, 63], ⟨456, false, (412219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 14, 55, 16, 104, 51, 103], ⟨27, true, (48397/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 15, 86, 89, 103, 50, 2], ⟨67, true, (26937/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 16, 87, 90, 52, 56, 29], ⟨78, true, (15229/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [66, 13, 87, 88, 94, 49, 44], ⟨378, true, (7439/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 83, 85, 13, 56, 50, 49], ⟨137, true, (363569/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 84, 86, 14, 41, 9, 94], ⟨367, true, (52023/500000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (52023/500000)⟩, ⟨137, true, (363569/1000000)⟩, ⟨378, true, (7439/50000)⟩, ⟨78, true, (15229/40000)⟩, ⟨67, true, (26937/200000)⟩, ⟨27, true, (48397/250000)⟩, ⟨456, false, (412219/1000000)⟩, ⟨16, true, (63899/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [66, 85, 87, 15, 29, 86, 21], ⟨167, true, (71801/500000)⟩⟩, ⟨.polynomial 93, [31, 70], ⟨148, true, (58663/250000)⟩⟩, ⟨.polynomial 62, [2, 90], ⟨35, true, (87987/125000)⟩⟩, ⟨.polynomial 0, [91, 20], ⟨58, true, (731521/1000000)⟩⟩, ⟨.polynomial 63, [103, 16], ⟨249, true, (703267/1000000)⟩⟩, ⟨.polynomial 64, [5, 93], ⟨135, true, (87987/125000)⟩⟩, ⟨.polynomial 65, [11, 113, 106], ⟨25, true, (94897/250000)⟩⟩, ⟨.polynomial 66, [115, 112, 25], ⟨48, true, (13507/40000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (13507/40000)⟩, ⟨25, true, (94897/250000)⟩, ⟨135, true, (87987/125000)⟩, ⟨249, true, (703267/1000000)⟩, ⟨58, true, (731521/1000000)⟩, ⟨35, true, (87987/125000)⟩, ⟨148, true, (58663/250000)⟩, ⟨167, true, (71801/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [115, 12, 96], ⟨56, true, (64137/200000)⟩⟩, ⟨.polynomial 1, [89, 0, 114], ⟨568, false, (46281/100000)⟩⟩, ⟨.polynomial 68, [17, 115, 96], ⟨18, true, (156899/500000)⟩⟩, ⟨.polynomial 69, [22, 112, 53], ⟨235, true, (372451/1000000)⟩⟩, ⟨.polynomial 70, [23, 111, 12], ⟨237, true, (161593/500000)⟩⟩, ⟨.polynomial 94, [115, 114, 26], ⟨245, true, (82559/250000)⟩⟩, ⟨.polynomial 71, [116, 113, 23], ⟨247, true, (6229/20000)⟩⟩, ⟨.polynomial 72, [114, 56, 32], ⟨278, true, (332659/1000000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (332659/1000000)⟩, ⟨247, true, (6229/20000)⟩, ⟨245, true, (82559/250000)⟩, ⟨237, true, (161593/500000)⟩, ⟨235, true, (372451/1000000)⟩, ⟨18, true, (156899/500000)⟩, ⟨568, false, (46281/100000)⟩, ⟨56, true, (64137/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨278, true, (332659/1000000)⟩, ⟨247, true, (6229/20000)⟩, ⟨245, true, (82559/250000)⟩, ⟨237, true, (161593/500000)⟩, ⟨235, true, (372451/1000000)⟩, ⟨18, true, (156899/500000)⟩, ⟨568, false, (46281/100000)⟩, ⟨56, true, (64137/200000)⟩, ⟨48, true, (13507/40000)⟩, ⟨25, true, (94897/250000)⟩, ⟨135, true, (87987/125000)⟩, ⟨249, true, (703267/1000000)⟩, ⟨58, true, (731521/1000000)⟩, ⟨35, true, (87987/125000)⟩, ⟨148, true, (58663/250000)⟩, ⟨167, true, (71801/500000)⟩, ⟨367, true, (52023/500000)⟩, ⟨137, true, (363569/1000000)⟩, ⟨378, true, (7439/50000)⟩, ⟨78, true, (15229/40000)⟩, ⟨67, true, (26937/200000)⟩, ⟨456, false, (412219/1000000)⟩, ⟨469, true, (353379/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨679, true, (103417/1000000)⟩, ⟨56, false, (273013/500000)⟩, ⟨578, true, (154481/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (237469/1000000)⟩, ⟨157, true, (93563/1000000)⟩, ⟨169, true, (46013/250000)⟩, ⟨357, true, (144049/1000000)⟩, ⟨78, false, (39041/62500)⟩, ⟨345, false, (298173/1000000)⟩, ⟨135, false, (874763/1000000)⟩, ⟨134, false, (28827/40000)⟩, ⟨234, true, (131421/1000000)⟩, ⟨689, false, (42699/100000)⟩, ⟨489, true, (338021/1000000)⟩, ⟨349, true, (449393/1000000)⟩, ⟨45, true, (160759/500000)⟩, ⟨379, true, (131187/1000000)⟩, ⟨47, true, (67759/500000)⟩, ⟨345, true, (125237/1000000)⟩, ⟨59, true, (62683/500000)⟩, ⟨358, true, (141699/1000000)⟩, ⟨38, true, (100631/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 51, 52, 56, 61, 62, 64, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [31, 41, 69], ⟨359, true, (92059/250000)⟩⟩, ⟨.polynomial 74, [78, 24, 69], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 75, [79, 78, 32], ⟨139, true, (92513/250000)⟩⟩, ⟨.polynomial 76, [76, 75, 30], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 77, [33, 74, 19], ⟨156, true, (66033/200000)⟩⟩, ⟨.polynomial 95, [75, 74, 29], ⟨569, true, (289417/1000000)⟩⟩, ⟨.polynomial 78, [32, 75, 73], ⟨589, true, (340481/1000000)⟩⟩, ⟨.polynomial 5, [20, 93, 53, 14, 69], ⟨36, true, (6969/62500)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (6969/62500)⟩, ⟨589, true, (340481/1000000)⟩, ⟨569, true, (289417/1000000)⟩, ⟨156, true, (66033/200000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (92513/250000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (92059/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [20, 95, 52, 13, 68], ⟨15, true, (49/400)⟩⟩, ⟨.polynomial 9, [100, 54, 22, 94, 68], ⟨38, true, (104437/1000000)⟩⟩, ⟨.polynomial 10, [53, 8, 88, 20, 45], ⟨358, true, (17889/125000)⟩⟩, ⟨.polynomial 12, [89, 8, 50, 9, 46], ⟨389, true, (117671/500000)⟩⟩, ⟨.polynomial 96, [48, 87, 14, 90, 45], ⟨248, true, (14399/100000)⟩⟩, ⟨.polynomial 15, [26, 94, 101, 17, 79], ⟨357, true, (9067/62500)⟩⟩, ⟨.polynomial 97, [27, 89, 54, 3, 76], ⟨345, true, (127183/1000000)⟩⟩, ⟨.polynomial 79, [6, 1, 103, 25, 79], ⟨157, true, (47481/500000)⟩⟩]
def state25 : List Endpoint := [⟨157, true, (47481/500000)⟩, ⟨345, true, (127183/1000000)⟩, ⟨357, true, (9067/62500)⟩, ⟨248, true, (14399/100000)⟩, ⟨389, true, (117671/500000)⟩, ⟨358, true, (17889/125000)⟩, ⟨38, true, (104437/1000000)⟩, ⟨15, true, (49/400)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 98, [104, 44, 28, 86, 41], ⟨578, true, (165039/1000000)⟩⟩, ⟨.polynomial 20, [24, 85, 103, 12, 23], ⟨16, true, (26157/200000)⟩⟩, ⟨.polynomial 99, [101, 12, 100, 40, 39], ⟨269, true, (7251/50000)⟩⟩, ⟨.polynomial 100, [61, 100, 107, 20, 84], ⟨457, true, (47199/500000)⟩⟩, ⟨.polynomial 101, [23, 4, 101, 37, 76], ⟨357, true, (73513/500000)⟩⟩, ⟨.polynomial 21, [22, 88, 21, 93, 75], ⟨478, true, (31989/200000)⟩⟩, ⟨.polynomial 81, [93, 14, 19, 29, 21, 4, 56], ⟨69, true, (25321/125000)⟩⟩, ⟨.polynomial 82, [93, 13, 39, 35, 2, 109, 55], ⟨356, true, (39821/250000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (39821/250000)⟩, ⟨69, true, (25321/125000)⟩, ⟨478, true, (31989/200000)⟩, ⟨357, true, (73513/500000)⟩, ⟨457, true, (47199/500000)⟩, ⟨269, true, (7251/50000)⟩, ⟨16, true, (26157/200000)⟩, ⟨578, true, (165039/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [15, 2, 29, 4, 36, 97, 73], ⟨47, true, (70053/500000)⟩⟩, ⟨.polynomial 85, [116, 20, 29, 7, 34, 102, 89], ⟨126, true, (65441/500000)⟩⟩, ⟨.polynomial 35, [66, 94, 101, 8, 34, 21, 88], ⟨146, true, (175189/1000000)⟩⟩, ⟨.polynomial 102, [118, 55, 31, 113, 36, 50, 91], ⟨268, true, (28611/250000)⟩⟩, ⟨.polynomial 103, [106, 9, 15, 104, 113, 50, 65], ⟨234, true, (69957/500000)⟩⟩, ⟨.polynomial 104, [43, 105, 27, 51, 107, 59, 64], ⟨689, true, (201541/1000000)⟩⟩, ⟨.polynomial 86, [21, 97, 35, 99, 42, 57, 79], ⟨79, true, (3093/20000)⟩⟩, ⟨.polynomial 38, [41, 98, 29, 100, 20, 58, 80], ⟨379, true, (66213/500000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (66213/500000)⟩, ⟨79, true, (3093/20000)⟩, ⟨689, true, (201541/1000000)⟩, ⟨234, true, (69957/500000)⟩, ⟨268, true, (28611/250000)⟩, ⟨146, true, (175189/1000000)⟩, ⟨126, true, (65441/500000)⟩, ⟨47, true, (70053/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨379, true, (66213/500000)⟩, ⟨79, true, (3093/20000)⟩, ⟨689, true, (201541/1000000)⟩, ⟨234, true, (69957/500000)⟩, ⟨268, true, (28611/250000)⟩, ⟨146, true, (175189/1000000)⟩, ⟨126, true, (65441/500000)⟩, ⟨47, true, (70053/500000)⟩, ⟨356, true, (39821/250000)⟩, ⟨69, true, (25321/125000)⟩, ⟨478, true, (31989/200000)⟩, ⟨357, true, (73513/500000)⟩, ⟨457, true, (47199/500000)⟩, ⟨269, true, (7251/50000)⟩, ⟨16, true, (26157/200000)⟩, ⟨578, true, (165039/1000000)⟩, ⟨157, true, (47481/500000)⟩, ⟨345, true, (127183/1000000)⟩, ⟨389, true, (117671/500000)⟩, ⟨358, true, (17889/125000)⟩, ⟨38, true, (104437/1000000)⟩, ⟨15, true, (49/400)⟩, ⟨36, true, (6969/62500)⟩, ⟨589, true, (340481/1000000)⟩, ⟨569, true, (289417/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (92513/250000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨247, true, (6229/20000)⟩, ⟨245, true, (82559/250000)⟩, ⟨237, true, (161593/500000)⟩, ⟨56, true, (64137/200000)⟩, ⟨48, true, (13507/40000)⟩, ⟨25, true, (94897/250000)⟩, ⟨135, true, (87987/125000)⟩, ⟨249, true, (703267/1000000)⟩, ⟨58, true, (731521/1000000)⟩, ⟨167, true, (71801/500000)⟩, ⟨367, true, (52023/500000)⟩, ⟨137, true, (363569/1000000)⟩, ⟨378, true, (7439/50000)⟩, ⟨78, true, (15229/40000)⟩, ⟨67, true, (26937/200000)⟩, ⟨56, false, (273013/500000)⟩, ⟨489, true, (338021/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨145, false, (143846051/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 35, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 57, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 105, [29, 2, 79, 44, 80, 23, 51], ⟨456, true, (73963/500000)⟩⟩, ⟨.polynomial 87, [23, 43, 39], ⟨37, true, (70047/200000)⟩⟩, ⟨.polynomial 41, [9, 87, 14], ⟨45, true, (20469/62500)⟩⟩, ⟨.polynomial 106, [10, 4, 72], ⟨49, true, (96939/250000)⟩⟩, ⟨.polynomial 45, [18, 87, 69], ⟨18, true, (63357/200000)⟩⟩, ⟨.polynomial 107, [88, 14, 7], ⟨89, true, (497109/1000000)⟩⟩, ⟨.polynomial 108, [86, 85, 5], ⟨245, true, (166963/500000)⟩⟩, ⟨.polynomial 53, [83, 7, 76], ⟨349, true, (56329/125000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (56329/125000)⟩, ⟨245, true, (166963/500000)⟩, ⟨89, true, (497109/1000000)⟩, ⟨18, true, (63357/200000)⟩, ⟨49, true, (96939/250000)⟩, ⟨45, true, (20469/62500)⟩, ⟨37, true, (70047/200000)⟩, ⟨456, true, (73963/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [19, 8, 74], ⟨359, true, (93113/250000)⟩⟩, ⟨.polynomial 89, [21, 79, 25], ⟨145, true, (7059/25000)⟩⟩, ⟨.polynomial 56, [20, 79, 74], ⟨489, true, (69189/200000)⟩⟩, ⟨.polynomial 90, [27, 78, 48], ⟨156, true, (82891/250000)⟩⟩, ⟨.polynomial 109, [27, 78, 76], ⟨589, true, (351039/1000000)⟩⟩, ⟨.polynomial 57, [37, 56], ⟨59, true, (6747/50000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (17941/25000)⟩⟩, ⟨.polynomial 61, [32], ⟨135, false, (872817/1000000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (872817/1000000)⟩, ⟨134, false, (17941/25000)⟩, ⟨59, true, (6747/50000)⟩, ⟨589, true, (351039/1000000)⟩, ⟨156, true, (82891/250000)⟩, ⟨489, true, (69189/200000)⟩, ⟨145, true, (7059/25000)⟩, ⟨359, true, (93113/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [50], ⟨345, false, (37013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 25, 48, 39, 101, 43, 85], ⟨169, true, (38873/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 29, 103, 16, 39, 52], ⟨157, true, (19047/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 30, 104, 17, 103, 45, 87], ⟨179, true, (30599/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 58, 62, 42, 56, 39, 35], ⟨568, true, (122271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 94, 30, 43, 53, 96, 10], ⟨468, true, (30869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 95, 31, 44, 63, 62, 86], ⟨678, true, (69407/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 90, 65, 108, 59, 2], ⟨578, true, (41561/250000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (41561/250000)⟩, ⟨678, true, (69407/500000)⟩, ⟨468, true, (30869/200000)⟩, ⟨568, true, (122271/500000)⟩, ⟨179, true, (30599/250000)⟩, ⟨157, true, (19047/200000)⟩, ⟨169, true, (38873/200000)⟩, ⟨345, false, (37013/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [84, 3, 107, 55, 84], ⟨56, false, (538953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [85, 4, 108, 56, 83, 12], ⟨689, false, (425563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [86, 2, 67, 111, 86], ⟨78, false, (617251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [86, 92, 110, 41, 28, 7, 91], ⟨679, true, (26061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 5, 111, 70, 116, 58, 110], ⟨236, true, (127681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 34, 35, 109, 111, 104, 56], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [83, 95, 34, 36, 58, 100, 40], ⟨467, true, (25591/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [84, 96, 35, 37, 66, 56, 20], ⟨469, true, (89439/250000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (89439/250000)⟩, ⟨467, true, (25591/200000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127681/1000000)⟩, ⟨679, true, (26061/250000)⟩, ⟨78, false, (617251/1000000)⟩, ⟨689, false, (425563/1000000)⟩, ⟨56, false, (538953/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 34, 45, 36, 25, 104, 103], ⟨456, true, (74199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 21, 107, 41, 16, 83], ⟨456, false, (406807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 15, 73, 45, 122, 67, 121], ⟨27, true, (212377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 16, 105, 47, 121, 66, 49], ⟨67, true, (34043/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [86, 17, 106, 48, 68, 72, 31], ⟨78, true, (193779/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [86, 17, 106, 107, 112, 64, 55], ⟨378, true, (6023/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 102, 104, 14, 72, 65, 64], ⟨137, true, (185839/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 103, 105, 15, 47, 9, 112], ⟨367, true, (1311/12500)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (1311/12500)⟩, ⟨137, true, (185839/500000)⟩, ⟨378, true, (6023/40000)⟩, ⟨78, true, (193779/500000)⟩, ⟨67, true, (34043/250000)⟩, ⟨27, true, (212377/1000000)⟩, ⟨456, false, (406807/1000000)⟩, ⟨456, true, (74199/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨367, true, (1311/12500)⟩, ⟨137, true, (185839/500000)⟩, ⟨378, true, (6023/40000)⟩, ⟨78, true, (193779/500000)⟩, ⟨67, true, (34043/250000)⟩, ⟨27, true, (212377/1000000)⟩, ⟨456, false, (406807/1000000)⟩, ⟨456, true, (74199/500000)⟩, ⟨469, true, (89439/250000)⟩, ⟨467, true, (25591/200000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127681/1000000)⟩, ⟨679, true, (26061/250000)⟩, ⟨78, false, (617251/1000000)⟩, ⟨689, false, (425563/1000000)⟩, ⟨56, false, (538953/1000000)⟩, ⟨578, true, (41561/250000)⟩, ⟨678, true, (69407/500000)⟩, ⟨468, true, (30869/200000)⟩, ⟨568, true, (122271/500000)⟩, ⟨179, true, (30599/250000)⟩, ⟨157, true, (19047/200000)⟩, ⟨169, true, (38873/200000)⟩, ⟨345, false, (37013/125000)⟩, ⟨135, false, (872817/1000000)⟩, ⟨134, false, (17941/25000)⟩, ⟨59, true, (6747/50000)⟩, ⟨156, true, (82891/250000)⟩, ⟨489, true, (69189/200000)⟩, ⟨359, true, (93113/250000)⟩, ⟨349, true, (56329/125000)⟩, ⟨89, true, (497109/1000000)⟩, ⟨18, true, (63357/200000)⟩, ⟨49, true, (96939/250000)⟩, ⟨45, true, (20469/62500)⟩, ⟨234, true, (69957/500000)⟩, ⟨268, true, (28611/250000)⟩, ⟨47, true, (70053/500000)⟩, ⟨356, true, (39821/250000)⟩, ⟨357, true, (73513/500000)⟩, ⟨345, true, (127183/1000000)⟩, ⟨358, true, (17889/125000)⟩, ⟨38, true, (104437/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 43, 44, 47, 48, 51, 57, 59, 60, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [44, 61, 63, 16, 27, 62, 22], ⟨167, true, (37363/250000)⟩⟩, ⟨.polynomial 93, [29, 48], ⟨148, true, (240153/1000000)⟩⟩, ⟨.polynomial 62, [2, 66], ⟨35, true, (70473/100000)⟩⟩, ⟨.polynomial 0, [67, 20], ⟨58, true, (92333/125000)⟩⟩, ⟨.polynomial 63, [77, 16], ⟨249, true, (352047/500000)⟩⟩, ⟨.polynomial 64, [5, 69], ⟨135, true, (70473/100000)⟩⟩, ⟨.polynomial 65, [11, 87, 80], ⟨25, true, (398377/1000000)⟩⟩, ⟨.polynomial 66, [89, 86, 25], ⟨48, true, (68069/200000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (68069/200000)⟩, ⟨25, true, (398377/1000000)⟩, ⟨135, true, (70473/100000)⟩, ⟨249, true, (352047/500000)⟩, ⟨58, true, (92333/125000)⟩, ⟨35, true, (70473/100000)⟩, ⟨148, true, (240153/1000000)⟩, ⟨167, true, (37363/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 67, [89, 12, 72], ⟨56, true, (80543/250000)⟩⟩, ⟨.polynomial 1, [66, 0, 88], ⟨568, false, (461323/1000000)⟩⟩, ⟨.polynomial 69, [21, 85, 48], ⟨235, true, (75993/200000)⟩⟩, ⟨.polynomial 70, [22, 84, 11], ⟨237, true, (325561/1000000)⟩⟩, ⟨.polynomial 94, [88, 87, 19], ⟨245, true, (167199/500000)⟩⟩, ⟨.polynomial 71, [89, 86, 22], ⟨247, true, (62791/200000)⟩⟩, ⟨.polynomial 72, [87, 50, 31], ⟨278, true, (173129/500000)⟩⟩, ⟨.polynomial 74, [85, 25, 77], ⟨138, true, (301051/1000000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (301051/1000000)⟩, ⟨278, true, (173129/500000)⟩, ⟨247, true, (62791/200000)⟩, ⟨245, true, (167199/500000)⟩, ⟨237, true, (325561/1000000)⟩, ⟨235, true, (75993/200000)⟩, ⟨568, false, (461323/1000000)⟩, ⟨56, true, (80543/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [86, 85, 38], ⟨139, true, (76073/200000)⟩⟩, ⟨.polynomial 76, [84, 83, 37], ⟨149, true, (77099/250000)⟩⟩, ⟨.polynomial 77, [39, 82, 17], ⟨156, true, (337687/1000000)⟩⟩, ⟨.polynomial 95, [83, 82, 31], ⟨569, true, (72561/250000)⟩⟩, ⟨.polynomial 78, [36, 83, 81], ⟨589, true, (88061/250000)⟩⟩, ⟨.polynomial 5, [18, 100, 63, 12, 78], ⟨36, true, (56581/500000)⟩⟩, ⟨.polynomial 6, [18, 102, 48, 54, 77], ⟨15, true, (63573/500000)⟩⟩, ⟨.polynomial 9, [107, 64, 20, 101, 77], ⟨38, true, (20943/200000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (20943/200000)⟩, ⟨15, true, (63573/500000)⟩, ⟨36, true, (56581/500000)⟩, ⟨589, true, (88061/250000)⟩, ⟨569, true, (72561/250000)⟩, ⟨156, true, (337687/1000000)⟩, ⟨149, true, (77099/250000)⟩, ⟨139, true, (76073/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 10, [64, 8, 95, 18, 49], ⟨358, true, (3617/25000)⟩⟩, ⟨.polynomial 12, [96, 8, 55, 9, 50], ⟨389, true, (59583/250000)⟩⟩, ⟨.polynomial 96, [61, 94, 13, 97, 49], ⟨248, true, (148971/1000000)⟩⟩, ⟨.polynomial 97, [24, 95, 61, 2, 84], ⟨345, true, (25767/200000)⟩⟩, ⟨.polynomial 79, [5, 67, 109, 22, 87], ⟨157, true, (48051/500000)⟩⟩, ⟨.polynomial 98, [110, 48, 25, 93, 44], ⟨578, true, (84829/500000)⟩⟩, ⟨.polynomial 20, [21, 92, 109, 11, 20], ⟨16, true, (133023/1000000)⟩⟩, ⟨.polynomial 99, [107, 11, 106, 39, 37], ⟨269, true, (148139/1000000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (148139/1000000)⟩, ⟨16, true, (133023/1000000)⟩, ⟨578, true, (84829/500000)⟩, ⟨157, true, (48051/500000)⟩, ⟨345, true, (25767/200000)⟩, ⟨248, true, (148971/1000000)⟩, ⟨389, true, (59583/250000)⟩, ⟨358, true, (3617/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 100, [69, 106, 113, 18, 92], ⟨457, true, (11987/125000)⟩⟩, ⟨.polynomial 101, [21, 4, 107, 34, 84], ⟨357, true, (30021/200000)⟩⟩, ⟨.polynomial 21, [20, 95, 19, 100, 83], ⟨478, true, (20493/125000)⟩⟩, ⟨.polynomial 81, [100, 13, 18, 26, 64, 4, 59], ⟨69, true, (209221/1000000)⟩⟩, ⟨.polynomial 82, [100, 12, 36, 32, 2, 115, 49], ⟨356, true, (163903/1000000)⟩⟩, ⟨.polynomial 29, [10, 106, 65, 48, 32, 47, 85], ⟨346, true, (79311/500000)⟩⟩, ⟨.polynomial 34, [15, 3, 70, 5, 34, 105, 83], ⟨47, true, (143299/1000000)⟩⟩, ⟨.polynomial 85, [123, 20, 28, 8, 32, 109, 98], ⟨126, true, (27153/200000)⟩⟩]
def state37 : List Endpoint := [⟨126, true, (27153/200000)⟩, ⟨47, true, (143299/1000000)⟩, ⟨346, true, (79311/500000)⟩, ⟨356, true, (163903/1000000)⟩, ⟨69, true, (209221/1000000)⟩, ⟨478, true, (20493/125000)⟩, ⟨357, true, (30021/200000)⟩, ⟨457, true, (11987/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 35, [74, 102, 108, 9, 32, 21, 97], ⟨146, true, (44997/250000)⟩⟩, ⟨.polynomial 102, [125, 60, 30, 120, 34, 51, 100], ⟨268, true, (23711/200000)⟩⟩, ⟨.polynomial 110, [24, 121, 122, 60, 75, 104, 56], ⟨14, true, (92931/500000)⟩⟩, ⟨.polynomial 103, [114, 11, 16, 112, 121, 51, 57], ⟨234, true, (14311/100000)⟩⟩, ⟨.polynomial 104, [42, 113, 28, 52, 115, 66, 69], ⟨689, true, (51597/250000)⟩⟩, ⟨.polynomial 86, [22, 106, 77, 108, 41, 65, 90], ⟨79, true, (157371/1000000)⟩⟩, ⟨.polynomial 38, [40, 107, 30, 109, 21, 66, 91], ⟨379, true, (26587/200000)⟩⟩, ⟨.polynomial 39, [38, 108, 111, 78, 128, 2, 91], ⟨67, true, (6897/50000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (6897/50000)⟩, ⟨379, true, (26587/200000)⟩, ⟨79, true, (157371/1000000)⟩, ⟨689, true, (51597/250000)⟩, ⟨234, true, (14311/100000)⟩, ⟨14, true, (92931/500000)⟩, ⟨268, true, (23711/200000)⟩, ⟨146, true, (44997/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨67, true, (6897/50000)⟩, ⟨379, true, (26587/200000)⟩, ⟨79, true, (157371/1000000)⟩, ⟨689, true, (51597/250000)⟩, ⟨234, true, (14311/100000)⟩, ⟨14, true, (92931/500000)⟩, ⟨268, true, (23711/200000)⟩, ⟨146, true, (44997/250000)⟩, ⟨126, true, (27153/200000)⟩, ⟨47, true, (143299/1000000)⟩, ⟨346, true, (79311/500000)⟩, ⟨356, true, (163903/1000000)⟩, ⟨69, true, (209221/1000000)⟩, ⟨478, true, (20493/125000)⟩, ⟨357, true, (30021/200000)⟩, ⟨457, true, (11987/125000)⟩, ⟨16, true, (133023/1000000)⟩, ⟨578, true, (84829/500000)⟩, ⟨157, true, (48051/500000)⟩, ⟨345, true, (25767/200000)⟩, ⟨389, true, (59583/250000)⟩, ⟨358, true, (3617/25000)⟩, ⟨15, true, (63573/500000)⟩, ⟨36, true, (56581/500000)⟩, ⟨589, true, (88061/250000)⟩, ⟨569, true, (72561/250000)⟩, ⟨149, true, (77099/250000)⟩, ⟨139, true, (76073/200000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨247, true, (62791/200000)⟩, ⟨245, true, (167199/500000)⟩, ⟨237, true, (325561/1000000)⟩, ⟨48, true, (68069/200000)⟩, ⟨25, true, (398377/1000000)⟩, ⟨135, true, (70473/100000)⟩, ⟨249, true, (352047/500000)⟩, ⟨58, true, (92333/125000)⟩, ⟨167, true, (37363/250000)⟩, ⟨367, true, (1311/12500)⟩, ⟨137, true, (185839/500000)⟩, ⟨378, true, (6023/40000)⟩, ⟨78, true, (193779/500000)⟩, ⟨56, false, (538953/1000000)⟩, ⟨489, true, (69189/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 105, [30, 3, 76, 43, 77, 24, 49], ⟨456, true, (152821/1000000)⟩⟩, ⟨.polynomial 87, [24, 1, 39], ⟨37, true, (177991/500000)⟩⟩, ⟨.polynomial 41, [11, 84, 17], ⟨45, true, (66439/200000)⟩⟩, ⟨.polynomial 106, [12, 5, 70], ⟨49, true, (39367/100000)⟩⟩, ⟨.polynomial 43, [86, 4, 69], ⟨56, true, (16197/50000)⟩⟩, ⟨.polynomial 88, [0, 63, 85], ⟨568, false, (91911/200000)⟩⟩, ⟨.polynomial 45, [22, 86, 69], ⟨18, true, (319023/1000000)⟩⟩, ⟨.polynomial 107, [87, 19, 10], ⟨89, true, (508609/1000000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (508609/1000000)⟩, ⟨18, true, (319023/1000000)⟩, ⟨568, false, (91911/200000)⟩, ⟨56, true, (16197/50000)⟩, ⟨49, true, (39367/100000)⟩, ⟨45, true, (66439/200000)⟩, ⟨37, true, (177991/500000)⟩, ⟨456, true, (152821/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 108, [85, 84, 7], ⟨245, true, (338821/1000000)⟩⟩, ⟨.polynomial 111, [17, 15, 72], ⟨128, true, (8683/25000)⟩⟩, ⟨.polynomial 112, [20, 81, 17], ⟨134, true, (43161/100000)⟩⟩, ⟨.polynomial 53, [84, 12, 78], ⟨349, true, (451141/1000000)⟩⟩, ⟨.polynomial 54, [26, 13, 76], ⟨359, true, (9401/25000)⟩⟩, ⟨.polynomial 89, [28, 81, 31], ⟨145, true, (142499/500000)⟩⟩, ⟨.polynomial 56, [27, 81, 76], ⟨489, true, (43743/125000)⟩⟩, ⟨.polynomial 90, [33, 80, 52], ⟨156, true, (169277/500000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (169277/500000)⟩, ⟨489, true, (43743/125000)⟩, ⟨145, true, (142499/500000)⟩, ⟨359, true, (9401/25000)⟩, ⟨349, true, (451141/1000000)⟩, ⟨134, true, (43161/100000)⟩, ⟨128, true, (8683/25000)⟩, ⟨245, true, (338821/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 109, [33, 80, 78], ⟨589, true, (177829/500000)⟩⟩, ⟨.polynomial 57, [42, 59], ⟨59, true, (137333/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (357501/500000)⟩⟩, ⟨.polynomial 60, [8], ⟨145, false, (56839/100000)⟩⟩, ⟨.polynomial 61, [39], ⟨135, false, (174233/200000)⟩⟩, ⟨.polynomial 61, [55], ⟨345, false, (29527/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 33, 17, 45, 103, 49, 88], ⟨169, true, (99603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 37, 105, 21, 45, 57], ⟨157, true, (96549/1000000)⟩⟩]
def state41 : List Endpoint := [⟨157, true, (96549/1000000)⟩, ⟨169, true, (99603/500000)⟩, ⟨345, false, (29527/100000)⟩, ⟨135, false, (174233/200000)⟩, ⟨145, false, (56839/100000)⟩, ⟨134, false, (357501/500000)⟩, ⟨59, true, (137333/1000000)⟩, ⟨589, true, (177829/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 38, 106, 22, 105, 51, 90], ⟨179, true, (12349/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [69, 63, 25, 48, 61, 46, 42], ⟨568, true, (248431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 96, 38, 49, 58, 98, 11], ⟨468, true, (155693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 97, 39, 50, 68, 67, 89], ⟨678, true, (140477/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 93, 28, 110, 64, 2], ⟨578, true, (170329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [87, 3, 109, 24, 87], ⟨56, false, (66883/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [88, 4, 110, 25, 86, 13], ⟨689, false, (210909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [89, 2, 72, 113, 89], ⟨78, false, (306583/500000)⟩⟩]
def state42 : List Endpoint := [⟨78, false, (306583/500000)⟩, ⟨689, false, (210909/500000)⟩, ⟨56, false, (66883/125000)⟩, ⟨578, true, (170329/1000000)⟩, ⟨678, true, (140477/1000000)⟩, ⟨468, true, (155693/1000000)⟩, ⟨568, true, (248431/1000000)⟩, ⟨179, true, (12349/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [89, 95, 112, 48, 34, 7, 94], ⟨679, true, (26179/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 5, 113, 33, 118, 64, 112], ⟨236, true, (8017/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 41, 42, 111, 113, 106, 62], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [86, 98, 41, 43, 64, 103, 48], ⟨467, true, (404/3125)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [87, 99, 42, 44, 71, 62, 21], ⟨469, true, (179707/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 21, 108, 48, 15, 17], ⟨456, false, (100393/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 14, 77, 52, 123, 71, 122], ⟨27, true, (223287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 15, 107, 54, 71, 75, 32], ⟨78, true, (195653/500000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (195653/500000)⟩, ⟨27, true, (223287/1000000)⟩, ⟨456, false, (100393/250000)⟩, ⟨469, true, (179707/500000)⟩, ⟨467, true, (404/3125)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (8017/62500)⟩, ⟨679, true, (26179/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (195653/500000)⟩, ⟨27, true, (223287/1000000)⟩, ⟨456, false, (100393/250000)⟩, ⟨469, true, (179707/500000)⟩, ⟨467, true, (404/3125)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (8017/62500)⟩, ⟨679, true, (26179/250000)⟩, ⟨78, false, (306583/500000)⟩, ⟨689, false, (210909/500000)⟩, ⟨56, false, (66883/125000)⟩, ⟨578, true, (170329/1000000)⟩, ⟨678, true, (140477/1000000)⟩, ⟨468, true, (155693/1000000)⟩, ⟨568, true, (248431/1000000)⟩, ⟨179, true, (12349/100000)⟩, ⟨157, true, (96549/1000000)⟩, ⟨169, true, (99603/500000)⟩, ⟨345, false, (29527/100000)⟩, ⟨135, false, (174233/200000)⟩, ⟨134, false, (357501/500000)⟩, ⟨59, true, (137333/1000000)⟩, ⟨156, true, (169277/500000)⟩, ⟨489, true, (43743/125000)⟩, ⟨359, true, (9401/25000)⟩, ⟨349, true, (451141/1000000)⟩, ⟨128, true, (8683/25000)⟩, ⟨245, true, (338821/1000000)⟩, ⟨89, true, (508609/1000000)⟩, ⟨18, true, (319023/1000000)⟩, ⟨568, false, (91911/200000)⟩, ⟨56, true, (16197/50000)⟩, ⟨49, true, (39367/100000)⟩, ⟨45, true, (66439/200000)⟩, ⟨234, true, (14311/100000)⟩, ⟨14, true, (92931/500000)⟩, ⟨268, true, (23711/200000)⟩, ⟨47, true, (143299/1000000)⟩, ⟨356, true, (163903/1000000)⟩, ⟨478, true, (20493/125000)⟩, ⟨357, true, (30021/200000)⟩, ⟨345, true, (25767/200000)⟩, ⟨389, true, (59583/250000)⟩, ⟨358, true, (3617/25000)⟩, ⟨139, true, (76073/200000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨135, true, (70473/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 44, 45, 46, 49, 51, 53, 54, 59, 60, 61, 67, 68, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [51, 15, 70, 71, 75, 45, 42], ⟨378, true, (2361/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [51, 66, 71, 40, 36, 30, 85], ⟨17, true, (135617/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 67, 69, 13, 48, 47, 46], ⟨137, true, (374877/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 68, 70, 14, 41, 8, 76], ⟨367, true, (3297/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [52, 69, 71, 15, 26, 70, 21], ⟨167, true, (19023/125000)⟩⟩, ⟨.polynomial 93, [28, 56], ⟨148, true, (242929/1000000)⟩⟩, ⟨.polynomial 62, [2, 74], ⟨35, true, (352677/500000)⟩⟩, ⟨.polynomial 0, [75, 19], ⟨58, true, (740327/1000000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (740327/1000000)⟩, ⟨35, true, (352677/500000)⟩, ⟨148, true, (242929/1000000)⟩, ⟨167, true, (19023/125000)⟩, ⟨367, true, (3297/31250)⟩, ⟨137, true, (374877/1000000)⟩, ⟨17, true, (135617/1000000)⟩, ⟨378, true, (2361/15625)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [85, 15], ⟨249, true, (352283/500000)⟩⟩, ⟨.polynomial 64, [5, 77], ⟨135, true, (352677/500000)⟩⟩, ⟨.polynomial 65, [11, 95, 88], ⟨25, true, (409287/1000000)⟩⟩, ⟨.polynomial 66, [97, 94, 24], ⟨48, true, (341693/1000000)⟩⟩, ⟨.polynomial 69, [18, 91, 50], ⟨235, true, (15407/40000)⟩⟩, ⟨.polynomial 70, [19, 90, 9], ⟨237, true, (40847/125000)⟩⟩, ⟨.polynomial 71, [94, 91, 18], ⟨247, true, (3941/12500)⟩⟩, ⟨.polynomial 72, [92, 51, 27], ⟨278, true, (11001/31250)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (11001/31250)⟩, ⟨247, true, (3941/12500)⟩, ⟨237, true, (40847/125000)⟩, ⟨235, true, (15407/40000)⟩, ⟨48, true, (341693/1000000)⟩, ⟨25, true, (409287/1000000)⟩, ⟨135, true, (352677/500000)⟩, ⟨249, true, (352283/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [90, 21, 82], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 75, [91, 90, 34], ⟨139, true, (192603/500000)⟩⟩, ⟨.polynomial 76, [89, 88, 33], ⟨149, true, (30949/100000)⟩⟩, ⟨.polynomial 77, [35, 87, 14], ⟨156, true, (341733/1000000)⟩⟩, ⟨.polynomial 95, [88, 87, 27], ⟨569, true, (72679/250000)⟩⟩, ⟨.polynomial 78, [32, 88, 86], ⟨589, true, (356329/1000000)⟩⟩, ⟨.polynomial 6, [14, 106, 43, 51, 81], ⟨15, true, (64269/500000)⟩⟩, ⟨.polynomial 9, [111, 66, 16, 105, 81], ⟨38, true, (20997/200000)⟩⟩]
def state46 : List Endpoint := [⟨38, true, (20997/200000)⟩, ⟨15, true, (64269/500000)⟩, ⟨589, true, (356329/1000000)⟩, ⟨569, true, (72679/250000)⟩, ⟨156, true, (341733/1000000)⟩, ⟨149, true, (30949/100000)⟩, ⟨139, true, (192603/500000)⟩, ⟨138, true, (12043/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [65, 7, 99, 14, 44], ⟨358, true, (29199/200000)⟩⟩, ⟨.polynomial 12, [100, 7, 50, 8, 45], ⟨389, true, (240071/1000000)⟩⟩, ⟨.polynomial 96, [60, 98, 53, 101, 44], ⟨248, true, (151791/1000000)⟩⟩, ⟨.polynomial 97, [20, 99, 60, 2, 88], ⟨345, true, (130173/1000000)⟩⟩, ⟨.polynomial 79, [5, 68, 113, 18, 91], ⟨157, true, (48427/500000)⟩⟩, ⟨.polynomial 98, [114, 43, 21, 97, 39], ⟨578, true, (171857/1000000)⟩⟩, ⟨.polynomial 113, [61, 35, 113, 68, 60], ⟨36, true, (22857/200000)⟩⟩, ⟨.polynomial 20, [62, 97, 114, 11, 61], ⟨16, true, (16839/125000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (16839/125000)⟩, ⟨36, true, (22857/200000)⟩, ⟨578, true, (171857/1000000)⟩, ⟨157, true, (48427/500000)⟩, ⟨345, true, (130173/1000000)⟩, ⟨248, true, (151791/1000000)⟩, ⟨389, true, (240071/1000000)⟩, ⟨358, true, (29199/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 99, [112, 11, 111, 35, 34], ⟨269, true, (150563/1000000)⟩⟩, ⟨.polynomial 100, [70, 111, 118, 18, 97], ⟨457, true, (1937/20000)⟩⟩, ⟨.polynomial 114, [35, 105, 32, 19, 89], ⟨47, true, (72397/500000)⟩⟩, ⟨.polynomial 101, [21, 6, 113, 32, 90], ⟨357, true, (151609/1000000)⟩⟩, ⟨.polynomial 21, [21, 101, 20, 106, 89], ⟨478, true, (165707/1000000)⟩⟩, ⟨.polynomial 81, [106, 6, 19, 68, 61, 5, 56], ⟨69, true, (106793/500000)⟩⟩, ⟨.polynomial 82, [106, 14, 34, 30, 2, 121, 46], ⟨356, true, (166301/1000000)⟩⟩, ⟨.polynomial 29, [12, 112, 62, 45, 30, 44, 91], ⟨346, true, (159821/1000000)⟩⟩]
def state48 : List Endpoint := [⟨346, true, (159821/1000000)⟩, ⟨356, true, (166301/1000000)⟩, ⟨69, true, (106793/500000)⟩, ⟨478, true, (165707/1000000)⟩, ⟨357, true, (151609/1000000)⟩, ⟨47, true, (72397/500000)⟩, ⟨457, true, (1937/20000)⟩, ⟨269, true, (150563/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨346, true, (159821/1000000)⟩, ⟨356, true, (166301/1000000)⟩, ⟨69, true, (106793/500000)⟩, ⟨478, true, (165707/1000000)⟩, ⟨357, true, (151609/1000000)⟩, ⟨47, true, (72397/500000)⟩, ⟨457, true, (1937/20000)⟩, ⟨269, true, (150563/1000000)⟩, ⟨16, true, (16839/125000)⟩, ⟨36, true, (22857/200000)⟩, ⟨578, true, (171857/1000000)⟩, ⟨157, true, (48427/500000)⟩, ⟨345, true, (130173/1000000)⟩, ⟨248, true, (151791/1000000)⟩, ⟨389, true, (240071/1000000)⟩, ⟨358, true, (29199/200000)⟩, ⟨38, true, (20997/200000)⟩, ⟨15, true, (64269/500000)⟩, ⟨589, true, (356329/1000000)⟩, ⟨569, true, (72679/250000)⟩, ⟨156, true, (341733/1000000)⟩, ⟨149, true, (30949/100000)⟩, ⟨139, true, (192603/500000)⟩, ⟨138, true, (12043/40000)⟩, ⟨247, true, (3941/12500)⟩, ⟨237, true, (40847/125000)⟩, ⟨235, true, (15407/40000)⟩, ⟨48, true, (341693/1000000)⟩, ⟨25, true, (409287/1000000)⟩, ⟨135, true, (352677/500000)⟩, ⟨249, true, (352283/500000)⟩, ⟨58, true, (740327/1000000)⟩, ⟨148, true, (242929/1000000)⟩, ⟨167, true, (19023/125000)⟩, ⟨367, true, (3297/31250)⟩, ⟨137, true, (374877/1000000)⟩, ⟨378, true, (2361/15625)⟩, ⟨78, true, (195653/500000)⟩, ⟨469, true, (179707/500000)⟩, ⟨368, true, (4603/40000)⟩, ⟨689, false, (210909/500000)⟩, ⟨56, false, (66883/125000)⟩, ⟨468, true, (155693/1000000)⟩, ⟨568, true, (248431/1000000)⟩, ⟨179, true, (12349/100000)⟩, ⟨169, true, (99603/500000)⟩, ⟨134, false, (357501/500000)⟩, ⟨489, true, (43743/125000)⟩, ⟨128, true, (8683/25000)⟩, ⟨245, true, (338821/1000000)⟩, ⟨89, true, (508609/1000000)⟩, ⟨18, true, (319023/1000000)⟩, ⟨56, true, (16197/50000)⟩, ⟨49, true, (39367/100000)⟩, ⟨45, true, (66439/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3108969600047/13805000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 43, 45, 49, 50, 53, 54, 55, 57, 60, 63, 66, 67, 68, 69, 71, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 85, [95, 20, 26, 8, 28, 81, 70], ⟨126, true, (27777/200000)⟩⟩, ⟨.polynomial 35, [55, 74, 80, 9, 28, 21, 69], ⟨146, true, (91381/500000)⟩⟩, ⟨.polynomial 102, [97, 45, 28, 92, 30, 41, 72], ⟨268, true, (120963/1000000)⟩⟩, ⟨.polynomial 110, [24, 93, 94, 45, 56, 76, 43], ⟨14, true, (94677/500000)⟩⟩, ⟨.polynomial 103, [86, 11, 17, 84, 93, 42, 44], ⟨234, true, (72951/500000)⟩⟩, ⟨.polynomial 104, [37, 85, 28, 43, 87, 50, 51], ⟨689, true, (208851/1000000)⟩⟩, ⟨.polynomial 86, [23, 78, 57, 80, 37, 50, 63], ⟨79, true, (79493/500000)⟩⟩, ⟨.polynomial 115, [95, 79, 55, 84, 20, 51, 68], ⟨148, true, (244177/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (244177/1000000)⟩, ⟨79, true, (79493/500000)⟩, ⟨689, true, (208851/1000000)⟩, ⟨234, true, (72951/500000)⟩, ⟨14, true, (94677/500000)⟩, ⟨268, true, (120963/1000000)⟩, ⟨146, true, (91381/500000)⟩, ⟨126, true, (27777/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [37, 80, 31, 82, 23, 52, 65], ⟨379, true, (13339/100000)⟩⟩, ⟨.polynomial 39, [61, 81, 84, 59, 101, 3, 65], ⟨67, true, (17507/125000)⟩⟩, ⟨.polynomial 105, [59, 4, 96, 57, 97, 28, 70], ⟨456, true, (155673/1000000)⟩⟩, ⟨.polynomial 87, [20, 1, 45], ⟨37, true, (71969/200000)⟩⟩, ⟨.polynomial 41, [17, 104, 18], ⟨45, true, (83661/250000)⟩⟩, ⟨.polynomial 106, [18, 6, 90], ⟨49, true, (19839/50000)⟩⟩, ⟨.polynomial 43, [106, 4, 89], ⟨56, true, (40757/125000)⟩⟩, ⟨.polynomial 88, [0, 83, 105], ⟨568, false, (457439/1000000)⟩⟩]
def state50 : List Endpoint := [⟨568, false, (457439/1000000)⟩, ⟨56, true, (40757/125000)⟩, ⟨49, true, (19839/50000)⟩, ⟨45, true, (83661/250000)⟩, ⟨37, true, (71969/200000)⟩, ⟨456, true, (155673/1000000)⟩, ⟨67, true, (17507/125000)⟩, ⟨379, true, (13339/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [24, 106, 89], ⟨18, true, (40089/125000)⟩⟩, ⟨.polynomial 107, [107, 19, 11], ⟨89, true, (515437/1000000)⟩⟩, ⟨.polynomial 108, [105, 104, 7], ⟨245, true, (341673/1000000)⟩⟩, ⟨.polynomial 111, [18, 16, 92], ⟨128, true, (22053/62500)⟩⟩, ⟨.polynomial 112, [20, 101, 18], ⟨134, true, (435583/1000000)⟩⟩, ⟨.polynomial 53, [104, 12, 98], ⟨349, true, (112899/250000)⟩⟩, ⟨.polynomial 54, [26, 13, 96], ⟨359, true, (377999/1000000)⟩⟩, ⟨.polynomial 89, [29, 101, 34], ⟨145, true, (17919/62500)⟩⟩]
def state51 : List Endpoint := [⟨145, true, (17919/62500)⟩, ⟨359, true, (377999/1000000)⟩, ⟨349, true, (112899/250000)⟩, ⟨134, true, (435583/1000000)⟩, ⟨128, true, (22053/62500)⟩, ⟨245, true, (341673/1000000)⟩, ⟨89, true, (515437/1000000)⟩, ⟨18, true, (40089/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [27, 101, 96], ⟨489, true, (351707/1000000)⟩⟩, ⟨.polynomial 90, [36, 100, 58], ⟨156, true, (171019/500000)⟩⟩, ⟨.polynomial 109, [36, 100, 98], ⟨589, true, (357857/1000000)⟩⟩, ⟨.polynomial 57, [46, 68], ⟨59, true, (138661/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (44581/62500)⟩⟩, ⟨.polynomial 60, [8], ⟨145, false, (564417/1000000)⟩⟩, ⟨.polynomial 61, [42], ⟨135, false, (869827/1000000)⟩⟩, ⟨.polynomial 61, [60], ⟨345, false, (147323/500000)⟩⟩]
def state52 : List Endpoint := [⟨345, false, (147323/500000)⟩, ⟨135, false, (869827/1000000)⟩, ⟨145, false, (564417/1000000)⟩, ⟨134, false, (44581/62500)⟩, ⟨59, true, (138661/1000000)⟩, ⟨589, true, (357857/1000000)⟩, ⟨156, true, (171019/500000)⟩, ⟨489, true, (351707/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨345, false, (147323/500000)⟩, ⟨135, false, (869827/1000000)⟩, ⟨145, false, (564417/1000000)⟩, ⟨134, false, (44581/62500)⟩, ⟨59, true, (138661/1000000)⟩, ⟨589, true, (357857/1000000)⟩, ⟨156, true, (171019/500000)⟩, ⟨489, true, (351707/1000000)⟩, ⟨359, true, (377999/1000000)⟩, ⟨349, true, (112899/250000)⟩, ⟨128, true, (22053/62500)⟩, ⟨245, true, (341673/1000000)⟩, ⟨89, true, (515437/1000000)⟩, ⟨18, true, (40089/125000)⟩, ⟨568, false, (457439/1000000)⟩, ⟨56, true, (40757/125000)⟩, ⟨49, true, (19839/50000)⟩, ⟨45, true, (83661/250000)⟩, ⟨37, true, (71969/200000)⟩, ⟨67, true, (17507/125000)⟩, ⟨148, true, (244177/1000000)⟩, ⟨79, true, (79493/500000)⟩, ⟨234, true, (72951/500000)⟩, ⟨14, true, (94677/500000)⟩, ⟨268, true, (120963/1000000)⟩, ⟨146, true, (91381/500000)⟩, ⟨126, true, (27777/200000)⟩, ⟨356, true, (166301/1000000)⟩, ⟨69, true, (106793/500000)⟩, ⟨478, true, (165707/1000000)⟩, ⟨357, true, (151609/1000000)⟩, ⟨47, true, (72397/500000)⟩, ⟨457, true, (1937/20000)⟩, ⟨16, true, (16839/125000)⟩, ⟨36, true, (22857/200000)⟩, ⟨578, true, (171857/1000000)⟩, ⟨345, true, (130173/1000000)⟩, ⟨389, true, (240071/1000000)⟩, ⟨358, true, (29199/200000)⟩, ⟨38, true, (20997/200000)⟩, ⟨15, true, (64269/500000)⟩, ⟨149, true, (30949/100000)⟩, ⟨139, true, (192603/500000)⟩, ⟨138, true, (12043/40000)⟩, ⟨247, true, (3941/12500)⟩, ⟨237, true, (40847/125000)⟩, ⟨48, true, (341693/1000000)⟩, ⟨25, true, (409287/1000000)⟩, ⟨135, true, (352677/500000)⟩, ⟨249, true, (352283/500000)⟩, ⟨58, true, (740327/1000000)⟩, ⟨367, true, (3297/31250)⟩, ⟨137, true, (374877/1000000)⟩, ⟨378, true, (2361/15625)⟩, ⟨78, true, (195653/500000)⟩, ⟨56, false, (66883/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 46, 47, 48, 49, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 66, 67, 68, 69, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 27, 15, 34, 91, 42, 77], ⟨169, true, (2017/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 31, 93, 19, 41, 49], ⟨157, true, (48537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 32, 94, 20, 93, 44, 79], ⟨179, true, (31001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [59, 54, 22, 37, 53, 41, 38], ⟨568, true, (250601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 85, 32, 38, 50, 87, 11], ⟨468, true, (78217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 86, 33, 39, 59, 58, 78], ⟨678, true, (17667/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [61, 82, 25, 98, 56, 2], ⟨578, true, (86117/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 3, 97, 22, 76], ⟨56, false, (266447/500000)⟩⟩]
def state53 : List Endpoint := [⟨56, false, (266447/500000)⟩, ⟨578, true, (86117/500000)⟩, ⟨678, true, (17667/125000)⟩, ⟨468, true, (78217/500000)⟩, ⟨568, true, (250601/1000000)⟩, ⟨179, true, (31001/250000)⟩, ⟨157, true, (48537/500000)⟩, ⟨169, true, (2017/10000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 4, 98, 23, 75, 13], ⟨689, false, (104867/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 2, 63, 101, 78], ⟨78, false, (611261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [78, 84, 100, 43, 31, 7, 83], ⟨679, true, (104979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 5, 101, 30, 106, 56, 100], ⟨236, true, (128567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 37, 38, 99, 101, 95, 55], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 87, 37, 39, 57, 92, 42], ⟨467, true, (129989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [77, 88, 38, 40, 63, 55, 21], ⟨469, true, (180353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 21, 97, 42, 15, 17], ⟨456, false, (39799/100000)⟩⟩]
def state54 : List Endpoint := [⟨456, false, (39799/100000)⟩, ⟨469, true, (180353/500000)⟩, ⟨467, true, (129989/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128567/1000000)⟩, ⟨679, true, (104979/1000000)⟩, ⟨78, false, (611261/1000000)⟩, ⟨689, false, (104867/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 14, 68, 46, 111, 63, 110], ⟨27, true, (3583/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 15, 96, 49, 63, 67, 30], ⟨78, true, (393461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [78, 15, 96, 97, 101, 61, 55], ⟨378, true, (151393/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 92, 97, 48, 42, 32, 110], ⟨17, true, (13631/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 93, 95, 13, 68, 63, 62], ⟨137, true, (941/2500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 94, 96, 14, 48, 8, 102], ⟨367, true, (105827/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [79, 95, 97, 15, 28, 96, 21], ⟨167, true, (76783/500000)⟩⟩, ⟨.polynomial 62, [1, 99], ⟨35, true, (705677/1000000)⟩⟩]
def state55 : List Endpoint := [⟨35, true, (705677/1000000)⟩, ⟨167, true, (76783/500000)⟩, ⟨367, true, (105827/1000000)⟩, ⟨137, true, (941/2500)⟩, ⟨17, true, (13631/100000)⟩, ⟨378, true, (151393/1000000)⟩, ⟨78, true, (393461/1000000)⟩, ⟨27, true, (3583/15625)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨35, true, (705677/1000000)⟩, ⟨167, true, (76783/500000)⟩, ⟨367, true, (105827/1000000)⟩, ⟨137, true, (941/2500)⟩, ⟨17, true, (13631/100000)⟩, ⟨378, true, (151393/1000000)⟩, ⟨78, true, (393461/1000000)⟩, ⟨27, true, (3583/15625)⟩, ⟨456, false, (39799/100000)⟩, ⟨469, true, (180353/500000)⟩, ⟨467, true, (129989/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (128567/1000000)⟩, ⟨679, true, (104979/1000000)⟩, ⟨78, false, (611261/1000000)⟩, ⟨689, false, (104867/250000)⟩, ⟨56, false, (266447/500000)⟩, ⟨578, true, (86117/500000)⟩, ⟨678, true, (17667/125000)⟩, ⟨468, true, (78217/500000)⟩, ⟨568, true, (250601/1000000)⟩, ⟨179, true, (31001/250000)⟩, ⟨157, true, (48537/500000)⟩, ⟨169, true, (2017/10000)⟩, ⟨345, false, (147323/500000)⟩, ⟨135, false, (869827/1000000)⟩, ⟨134, false, (44581/62500)⟩, ⟨59, true, (138661/1000000)⟩, ⟨489, true, (351707/1000000)⟩, ⟨359, true, (377999/1000000)⟩, ⟨349, true, (112899/250000)⟩, ⟨128, true, (22053/62500)⟩, ⟨245, true, (341673/1000000)⟩, ⟨89, true, (515437/1000000)⟩, ⟨18, true, (40089/125000)⟩, ⟨568, false, (457439/1000000)⟩, ⟨56, true, (40757/125000)⟩, ⟨49, true, (19839/50000)⟩, ⟨45, true, (83661/250000)⟩, ⟨148, true, (244177/1000000)⟩, ⟨234, true, (72951/500000)⟩, ⟨268, true, (120963/1000000)⟩, ⟨356, true, (166301/1000000)⟩, ⟨357, true, (151609/1000000)⟩, ⟨47, true, (72397/500000)⟩, ⟨345, true, (130173/1000000)⟩, ⟨38, true, (20997/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 46, 48, 51, 54, 55, 60, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [66, 18], ⟨58, true, (370593/500000)⟩⟩, ⟨.polynomial 63, [75, 14], ⟨249, true, (704829/1000000)⟩⟩, ⟨.polynomial 64, [4, 68], ⟨135, true, (705677/1000000)⟩⟩, ⟨.polynomial 65, [10, 85, 78], ⟨25, true, (25957/62500)⟩⟩, ⟨.polynomial 66, [87, 84, 23], ⟨48, true, (171217/500000)⟩⟩, ⟨.polynomial 69, [17, 81, 47], ⟨235, true, (96967/250000)⟩⟩, ⟨.polynomial 70, [18, 80, 8], ⟨237, true, (163697/500000)⟩⟩, ⟨.polynomial 71, [84, 81, 17], ⟨247, true, (315989/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (315989/1000000)⟩, ⟨237, true, (163697/500000)⟩, ⟨235, true, (96967/250000)⟩, ⟨48, true, (171217/500000)⟩, ⟨25, true, (25957/62500)⟩, ⟨135, true, (705677/1000000)⟩, ⟨249, true, (704829/1000000)⟩, ⟨58, true, (370593/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 72, [82, 49, 26], ⟨278, true, (355299/1000000)⟩⟩, ⟨.polynomial 74, [81, 20, 73], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 75, [82, 81, 33], ⟨139, true, (3877/10000)⟩⟩, ⟨.polynomial 76, [80, 79, 32], ⟨149, true, (77501/250000)⟩⟩, ⟨.polynomial 77, [34, 78, 13], ⟨156, true, (8591/25000)⟩⟩, ⟨.polynomial 95, [79, 78, 26], ⟨569, true, (290979/1000000)⟩⟩, ⟨.polynomial 78, [31, 79, 77], ⟨589, true, (179117/500000)⟩⟩, ⟨.polynomial 4, [100, 14, 11, 61, 76], ⟨28, true, (32097/250000)⟩⟩]
def state57 : List Endpoint := [⟨28, true, (32097/250000)⟩, ⟨589, true, (179117/500000)⟩, ⟨569, true, (290979/1000000)⟩, ⟨156, true, (8591/25000)⟩, ⟨149, true, (77501/250000)⟩, ⟨139, true, (3877/10000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨278, true, (355299/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 6, [15, 97, 43, 50, 73], ⟨15, true, (129379/1000000)⟩⟩, ⟨.polynomial 10, [62, 7, 90, 14, 43], ⟨358, true, (146951/1000000)⟩⟩, ⟨.polynomial 12, [91, 7, 48, 8, 44], ⟨389, true, (241163/1000000)⟩⟩, ⟨.polynomial 96, [59, 89, 51, 92, 43], ⟨248, true, (76947/500000)⟩⟩, ⟨.polynomial 97, [20, 90, 58, 2, 79], ⟨345, true, (130981/1000000)⟩⟩, ⟨.polynomial 79, [4, 64, 103, 18, 82], ⟨157, true, (48627/500000)⟩⟩, ⟨.polynomial 98, [104, 42, 21, 88, 38], ⟨578, true, (34617/200000)⟩⟩, ⟨.polynomial 113, [59, 34, 103, 65, 58], ⟨36, true, (23167/200000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (23167/200000)⟩, ⟨578, true, (34617/200000)⟩, ⟨157, true, (48627/500000)⟩, ⟨345, true, (130981/1000000)⟩, ⟨248, true, (76947/500000)⟩, ⟨389, true, (241163/1000000)⟩, ⟨358, true, (146951/1000000)⟩, ⟨15, true, (129379/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 20, [60, 88, 104, 11, 59], ⟨16, true, (136153/1000000)⟩⟩, ⟨.polynomial 99, [102, 11, 101, 34, 33], ⟨269, true, (152281/1000000)⟩⟩, ⟨.polynomial 100, [70, 101, 108, 18, 88], ⟨457, true, (19463/200000)⟩⟩, ⟨.polynomial 114, [34, 96, 31, 19, 82], ⟨47, true, (146789/1000000)⟩⟩, ⟨.polynomial 101, [21, 6, 103, 31, 83], ⟨357, true, (152367/1000000)⟩⟩, ⟨.polynomial 21, [21, 92, 20, 97, 82], ⟨478, true, (33339/200000)⟩⟩, ⟨.polynomial 116, [14, 12, 29, 109, 86], ⟨38, true, (105247/1000000)⟩⟩, ⟨.polynomial 81, [98, 7, 20, 67, 60, 6, 56], ⟨69, true, (108441/500000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (108441/500000)⟩, ⟨38, true, (105247/1000000)⟩, ⟨478, true, (33339/200000)⟩, ⟨357, true, (152367/1000000)⟩, ⟨47, true, (146789/1000000)⟩, ⟨457, true, (19463/200000)⟩, ⟨269, true, (152281/1000000)⟩, ⟨16, true, (136153/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [98, 1, 34, 31, 3, 112, 46], ⟨356, true, (33503/200000)⟩⟩, ⟨.polynomial 29, [13, 104, 61, 45, 31, 44, 85], ⟨346, true, (160457/1000000)⟩⟩, ⟨.polynomial 85, [119, 21, 28, 9, 30, 106, 95], ⟨126, true, (70389/500000)⟩⟩, ⟨.polynomial 35, [73, 99, 105, 10, 30, 22, 94], ⟨146, true, (184209/1000000)⟩⟩, ⟨.polynomial 102, [121, 56, 30, 116, 32, 47, 97], ⟨268, true, (122271/1000000)⟩⟩, ⟨.polynomial 110, [25, 117, 118, 56, 74, 101, 52], ⟨14, true, (191383/1000000)⟩⟩, ⟨.polynomial 103, [111, 12, 18, 109, 117, 47, 53], ⟨234, true, (147853/1000000)⟩⟩, ⟨.polynomial 104, [78, 110, 29, 48, 112, 62, 65], ⟨689, true, (42077/200000)⟩⟩]
def state60 : List Endpoint := [⟨689, true, (42077/200000)⟩, ⟨234, true, (147853/1000000)⟩, ⟨14, true, (191383/1000000)⟩, ⟨268, true, (122271/1000000)⟩, ⟨146, true, (184209/1000000)⟩, ⟨126, true, (70389/500000)⟩, ⟨346, true, (160457/1000000)⟩, ⟨356, true, (33503/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨689, true, (42077/200000)⟩, ⟨234, true, (147853/1000000)⟩, ⟨14, true, (191383/1000000)⟩, ⟨268, true, (122271/1000000)⟩, ⟨146, true, (184209/1000000)⟩, ⟨126, true, (70389/500000)⟩, ⟨346, true, (160457/1000000)⟩, ⟨356, true, (33503/200000)⟩, ⟨69, true, (108441/500000)⟩, ⟨38, true, (105247/1000000)⟩, ⟨478, true, (33339/200000)⟩, ⟨357, true, (152367/1000000)⟩, ⟨47, true, (146789/1000000)⟩, ⟨457, true, (19463/200000)⟩, ⟨16, true, (136153/1000000)⟩, ⟨36, true, (23167/200000)⟩, ⟨578, true, (34617/200000)⟩, ⟨157, true, (48627/500000)⟩, ⟨345, true, (130981/1000000)⟩, ⟨248, true, (76947/500000)⟩, ⟨389, true, (241163/1000000)⟩, ⟨358, true, (146951/1000000)⟩, ⟨15, true, (129379/1000000)⟩, ⟨589, true, (179117/500000)⟩, ⟨569, true, (290979/1000000)⟩, ⟨149, true, (77501/250000)⟩, ⟨139, true, (3877/10000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨247, true, (315989/1000000)⟩, ⟨237, true, (163697/500000)⟩, ⟨48, true, (171217/500000)⟩, ⟨25, true, (25957/62500)⟩, ⟨135, true, (705677/1000000)⟩, ⟨249, true, (704829/1000000)⟩, ⟨58, true, (370593/500000)⟩, ⟨35, true, (705677/1000000)⟩, ⟨167, true, (76783/500000)⟩, ⟨367, true, (105827/1000000)⟩, ⟨137, true, (941/2500)⟩, ⟨378, true, (151393/1000000)⟩, ⟨78, true, (393461/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (266447/500000)⟩, ⟨179, true, (31001/250000)⟩, ⟨489, true, (351707/1000000)⟩, ⟨128, true, (22053/62500)⟩, ⟨245, true, (341673/1000000)⟩, ⟨89, true, (515437/1000000)⟩, ⟨18, true, (40089/125000)⟩, ⟨56, true, (40757/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 51, 56, 61, 68, 71, 72, 73, 74, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 86, [22, 66, 48, 68, 34, 43, 52], ⟨79, true, (159849/1000000)⟩⟩, ⟨.polynomial 115, [82, 67, 46, 72, 20, 44, 57], ⟨148, true, (123227/500000)⟩⟩, ⟨.polynomial 38, [34, 68, 29, 70, 23, 45, 54], ⟨379, true, (66829/500000)⟩⟩, ⟨.polynomial 39, [52, 69, 72, 50, 88, 3, 54], ⟨67, true, (28293/200000)⟩⟩, ⟨.polynomial 105, [50, 4, 83, 48, 84, 27, 59], ⟨456, true, (157339/1000000)⟩⟩, ⟨.polynomial 87, [20, 1, 42], ⟨37, true, (363127/1000000)⟩⟩, ⟨.polynomial 41, [18, 91, 19], ⟨45, true, (21069/62500)⟩⟩, ⟨.polynomial 106, [19, 6, 78], ⟨49, true, (199819/500000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (199819/500000)⟩, ⟨45, true, (21069/62500)⟩, ⟨37, true, (363127/1000000)⟩, ⟨456, true, (157339/1000000)⟩, ⟨67, true, (28293/200000)⟩, ⟨379, true, (66829/500000)⟩, ⟨148, true, (123227/500000)⟩, ⟨79, true, (159849/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [93, 4, 77], ⟨56, true, (65493/200000)⟩⟩, ⟨.polynomial 88, [0, 71, 92], ⟨568, false, (45603/100000)⟩⟩, ⟨.polynomial 45, [24, 93, 77], ⟨18, true, (322153/1000000)⟩⟩, ⟨.polynomial 107, [94, 19, 11], ⟨89, true, (520267/1000000)⟩⟩, ⟨.polynomial 108, [92, 91, 7], ⟨245, true, (343339/1000000)⟩⟩, ⟨.polynomial 111, [18, 16, 80], ⟨128, true, (356049/1000000)⟩⟩, ⟨.polynomial 112, [20, 89, 18], ⟨134, true, (218833/500000)⟩⟩, ⟨.polynomial 89, [28, 87, 32], ⟨145, true, (287569/1000000)⟩⟩]
def state62 : List Endpoint := [⟨145, true, (287569/1000000)⟩, ⟨134, true, (218833/500000)⟩, ⟨128, true, (356049/1000000)⟩, ⟨245, true, (343339/1000000)⟩, ⟨89, true, (520267/1000000)⟩, ⟨18, true, (322153/1000000)⟩, ⟨568, false, (45603/100000)⟩, ⟨56, true, (65493/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [26, 87, 82], ⟨489, true, (70539/200000)⟩⟩, ⟨.polynomial 90, [34, 86, 53], ⟨156, true, (17191/50000)⟩⟩, ⟨.polynomial 109, [34, 86, 84], ⟨589, true, (71817/200000)⟩⟩, ⟨.polynomial 57, [43, 61], ⟨59, true, (34851/250000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (712431/1000000)⟩⟩, ⟨.polynomial 60, [6], ⟨145, false, (281167/500000)⟩⟩, ⟨.polynomial 61, [40], ⟨135, false, (869019/1000000)⟩⟩, ⟨.polynomial 61, [55], ⟨345, false, (294323/1000000)⟩⟩]
def state63 : List Endpoint := [⟨345, false, (294323/1000000)⟩, ⟨135, false, (869019/1000000)⟩, ⟨145, false, (281167/500000)⟩, ⟨134, false, (712431/1000000)⟩, ⟨59, true, (34851/250000)⟩, ⟨589, true, (71817/200000)⟩, ⟨156, true, (17191/50000)⟩, ⟨489, true, (70539/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 31, 15, 39, 108, 50, 94], ⟨169, true, (101551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 36, 110, 19, 47, 57], ⟨157, true, (48683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 37, 111, 20, 110, 52, 96], ⟨179, true, (124269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [77, 64, 23, 42, 61, 48, 43], ⟨568, true, (6299/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [91, 102, 36, 43, 58, 104, 11], ⟨468, true, (157137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [92, 103, 37, 44, 69, 68, 95], ⟨678, true, (141883/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [72, 99, 26, 115, 65, 37], ⟨357, true, (38097/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [73, 100, 27, 116, 65, 3], ⟨578, true, (86661/500000)⟩⟩]
def state64 : List Endpoint := [⟨578, true, (86661/500000)⟩, ⟨357, true, (38097/250000)⟩, ⟨678, true, (141883/1000000)⟩, ⟨468, true, (157137/1000000)⟩, ⟨568, true, (6299/25000)⟩, ⟨179, true, (124269/1000000)⟩, ⟨157, true, (48683/500000)⟩, ⟨169, true, (101551/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [94, 4, 115, 23, 94], ⟨56, false, (106307/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [95, 5, 116, 24, 93, 14], ⟨689, false, (417929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [96, 2, 74, 119, 96], ⟨78, false, (610173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [96, 102, 118, 49, 34, 8, 101], ⟨679, true, (52559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 6, 119, 32, 124, 65, 118], ⟨236, true, (5149/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [94, 104, 40, 42, 65, 109, 47], ⟨467, true, (130401/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [95, 105, 41, 43, 71, 63, 21], ⟨469, true, (361369/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 21, 114, 46, 15, 17], ⟨456, false, (396119/1000000)⟩⟩]
def state65 : List Endpoint := [⟨456, false, (396119/1000000)⟩, ⟨469, true, (361369/1000000)⟩, ⟨467, true, (130401/1000000)⟩, ⟨236, true, (5149/40000)⟩, ⟨679, true, (52559/500000)⟩, ⟨78, false, (610173/1000000)⟩, ⟨689, false, (417929/1000000)⟩, ⟨56, false, (106307/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨456, false, (396119/1000000)⟩, ⟨469, true, (361369/1000000)⟩, ⟨467, true, (130401/1000000)⟩, ⟨236, true, (5149/40000)⟩, ⟨679, true, (52559/500000)⟩, ⟨78, false, (610173/1000000)⟩, ⟨689, false, (417929/1000000)⟩, ⟨56, false, (106307/200000)⟩, ⟨578, true, (86661/500000)⟩, ⟨357, true, (38097/250000)⟩, ⟨678, true, (141883/1000000)⟩, ⟨468, true, (157137/1000000)⟩, ⟨568, true, (6299/25000)⟩, ⟨179, true, (124269/1000000)⟩, ⟨157, true, (48683/500000)⟩, ⟨169, true, (101551/500000)⟩, ⟨345, false, (294323/1000000)⟩, ⟨135, false, (869019/1000000)⟩, ⟨145, false, (281167/500000)⟩, ⟨134, false, (712431/1000000)⟩, ⟨59, true, (34851/250000)⟩, ⟨156, true, (17191/50000)⟩, ⟨489, true, (70539/200000)⟩, ⟨128, true, (356049/1000000)⟩, ⟨245, true, (343339/1000000)⟩, ⟨89, true, (520267/1000000)⟩, ⟨18, true, (322153/1000000)⟩, ⟨568, false, (45603/100000)⟩, ⟨56, true, (65493/200000)⟩, ⟨49, true, (199819/500000)⟩, ⟨45, true, (21069/62500)⟩, ⟨379, true, (66829/500000)⟩, ⟨148, true, (123227/500000)⟩, ⟨234, true, (147853/1000000)⟩, ⟨14, true, (191383/1000000)⟩, ⟨268, true, (122271/1000000)⟩, ⟨356, true, (33503/200000)⟩, ⟨38, true, (105247/1000000)⟩, ⟨478, true, (33339/200000)⟩, ⟨47, true, (146789/1000000)⟩, ⟨457, true, (19463/200000)⟩, ⟨345, true, (130981/1000000)⟩, ⟨389, true, (241163/1000000)⟩, ⟨139, true, (3877/10000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨48, true, (171217/500000)⟩, ⟨25, true, (25957/62500)⟩, ⟨135, true, (705677/1000000)⟩, ⟨58, true, (370593/500000)⟩, ⟨137, true, (941/2500)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨149, false, (6221776700303/11000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 41, 42, 43, 47, 49, 50, 52, 53, 58, 60, 66, 67, 70, 71, 72, 74, 78, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 14, 49, 9, 88, 46, 87], ⟨27, true, (232603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [18, 15, 50, 10, 17, 20], ⟨347, false, (225757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 16, 74, 42, 47, 50, 28], ⟨78, true, (78993/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [58, 16, 74, 75, 79, 47, 45], ⟨378, true, (151573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [58, 70, 75, 42, 38, 30, 88], ⟨17, true, (136773/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 71, 73, 13, 52, 49, 48], ⟨137, true, (188601/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 72, 74, 14, 42, 56, 80], ⟨367, true, (10599/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [59, 73, 75, 15, 28, 74, 22], ⟨167, true, (19291/125000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (19291/125000)⟩, ⟨367, true, (10599/100000)⟩, ⟨137, true, (188601/500000)⟩, ⟨17, true, (136773/1000000)⟩, ⟨378, true, (151573/1000000)⟩, ⟨78, true, (78993/200000)⟩, ⟨347, false, (225757/500000)⟩, ⟨27, true, (232603/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 62, [1, 77], ⟨35, true, (8823/12500)⟩⟩, ⟨.polynomial 0, [78, 19], ⟨58, true, (741733/1000000)⟩⟩, ⟨.polynomial 63, [87, 14], ⟨249, true, (88121/125000)⟩⟩, ⟨.polynomial 64, [4, 80], ⟨135, true, (8823/12500)⟩⟩, ⟨.polynomial 65, [11, 97, 90], ⟨25, true, (418603/1000000)⟩⟩, ⟨.polynomial 66, [99, 96, 24], ⟨48, true, (343137/1000000)⟩⟩, ⟨.polynomial 69, [17, 93, 50], ⟨235, true, (9731/25000)⟩⟩, ⟨.polynomial 70, [18, 92, 8], ⟨237, true, (65543/200000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (65543/200000)⟩, ⟨235, true, (9731/25000)⟩, ⟨48, true, (343137/1000000)⟩, ⟨25, true, (418603/1000000)⟩, ⟨135, true, (8823/12500)⟩, ⟨249, true, (88121/125000)⟩, ⟨58, true, (741733/1000000)⟩, ⟨35, true, (8823/12500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [96, 93, 18], ⟨247, true, (316401/1000000)⟩⟩, ⟨.polynomial 72, [94, 52, 27], ⟨278, true, (178577/500000)⟩⟩, ⟨.polynomial 73, [27, 49, 86], ⟨359, true, (189523/500000)⟩⟩, ⟨.polynomial 75, [94, 93, 34], ⟨139, true, (194551/500000)⟩⟩, ⟨.polynomial 76, [92, 91, 33], ⟨149, true, (310269/1000000)⟩⟩, ⟨.polynomial 77, [35, 90, 13], ⟨156, true, (172347/500000)⟩⟩, ⟨.polynomial 95, [91, 90, 26], ⟨569, true, (145559/500000)⟩⟩, ⟨.polynomial 78, [31, 91, 89], ⟨589, true, (179661/500000)⟩⟩]
def state68 : List Endpoint := [⟨589, true, (179661/500000)⟩, ⟨569, true, (145559/500000)⟩, ⟨156, true, (172347/500000)⟩, ⟨149, true, (310269/1000000)⟩, ⟨139, true, (194551/500000)⟩, ⟨359, true, (189523/500000)⟩, ⟨278, true, (178577/500000)⟩, ⟨247, true, (316401/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 4, [112, 14, 11, 61, 88], ⟨28, true, (25793/200000)⟩⟩, ⟨.polynomial 6, [15, 109, 45, 51, 86], ⟨15, true, (64969/500000)⟩⟩, ⟨.polynomial 10, [67, 70, 102, 14, 45], ⟨358, true, (36873/250000)⟩⟩, ⟨.polynomial 96, [60, 100, 51, 103, 43], ⟨248, true, (77603/500000)⟩⟩, ⟨.polynomial 97, [19, 101, 58, 1, 90], ⟨345, true, (65809/500000)⟩⟩, ⟨.polynomial 79, [3, 38, 114, 17, 93], ⟨157, true, (97483/1000000)⟩⟩, ⟨.polynomial 117, [21, 99, 115, 66, 37], ⟨357, true, (76403/500000)⟩⟩, ⟨.polynomial 98, [116, 43, 21, 100, 38], ⟨578, true, (173861/1000000)⟩⟩]
def state69 : List Endpoint := [⟨578, true, (173861/1000000)⟩, ⟨357, true, (76403/500000)⟩, ⟨157, true, (97483/1000000)⟩, ⟨345, true, (65809/500000)⟩, ⟨248, true, (77603/500000)⟩, ⟨358, true, (36873/250000)⟩, ⟨15, true, (64969/500000)⟩, ⟨28, true, (25793/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 113, [60, 82, 115, 68, 59], ⟨36, true, (29199/250000)⟩⟩, ⟨.polynomial 20, [61, 100, 116, 11, 60], ⟨16, true, (34269/250000)⟩⟩, ⟨.polynomial 99, [114, 11, 113, 35, 34], ⟨269, true, (153189/1000000)⟩⟩, ⟨.polynomial 100, [74, 113, 120, 18, 100], ⟨457, true, (3057/31250)⟩⟩, ⟨.polynomial 114, [35, 108, 31, 19, 95], ⟨47, true, (147949/1000000)⟩⟩, ⟨.polynomial 118, [21, 108, 20, 68, 35], ⟨279, true, (80581/500000)⟩⟩, ⟨.polynomial 21, [21, 104, 20, 109, 95], ⟨478, true, (167257/1000000)⟩⟩, ⟨.polynomial 116, [14, 12, 29, 121, 99], ⟨38, true, (52747/500000)⟩⟩]
def state70 : List Endpoint := [⟨38, true, (52747/500000)⟩, ⟨478, true, (167257/1000000)⟩, ⟨279, true, (80581/500000)⟩, ⟨47, true, (147949/1000000)⟩, ⟨457, true, (3057/31250)⟩, ⟨269, true, (153189/1000000)⟩, ⟨16, true, (34269/250000)⟩, ⟨36, true, (29199/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨38, true, (52747/500000)⟩, ⟨478, true, (167257/1000000)⟩, ⟨279, true, (80581/500000)⟩, ⟨47, true, (147949/1000000)⟩, ⟨457, true, (3057/31250)⟩, ⟨269, true, (153189/1000000)⟩, ⟨16, true, (34269/250000)⟩, ⟨36, true, (29199/250000)⟩, ⟨578, true, (173861/1000000)⟩, ⟨357, true, (76403/500000)⟩, ⟨157, true, (97483/1000000)⟩, ⟨345, true, (65809/500000)⟩, ⟨248, true, (77603/500000)⟩, ⟨358, true, (36873/250000)⟩, ⟨15, true, (64969/500000)⟩, ⟨589, true, (179661/500000)⟩, ⟨569, true, (145559/500000)⟩, ⟨156, true, (172347/500000)⟩, ⟨149, true, (310269/1000000)⟩, ⟨139, true, (194551/500000)⟩, ⟨359, true, (189523/500000)⟩, ⟨247, true, (316401/1000000)⟩, ⟨237, true, (65543/200000)⟩, ⟨235, true, (9731/25000)⟩, ⟨48, true, (343137/1000000)⟩, ⟨25, true, (418603/1000000)⟩, ⟨135, true, (8823/12500)⟩, ⟨249, true, (88121/125000)⟩, ⟨58, true, (741733/1000000)⟩, ⟨35, true, (8823/12500)⟩, ⟨167, true, (19291/125000)⟩, ⟨367, true, (10599/100000)⟩, ⟨137, true, (188601/500000)⟩, ⟨378, true, (151573/1000000)⟩, ⟨78, true, (78993/200000)⟩, ⟨469, true, (361369/1000000)⟩, ⟨236, true, (5149/40000)⟩, ⟨78, false, (610173/1000000)⟩, ⟨689, false, (417929/1000000)⟩, ⟨56, false, (106307/200000)⟩, ⟨468, true, (157137/1000000)⟩, ⟨568, true, (6299/25000)⟩, ⟨179, true, (124269/1000000)⟩, ⟨169, true, (101551/500000)⟩, ⟨135, false, (869019/1000000)⟩, ⟨134, false, (712431/1000000)⟩, ⟨489, true, (70539/200000)⟩, ⟨128, true, (356049/1000000)⟩, ⟨245, true, (343339/1000000)⟩, ⟨89, true, (520267/1000000)⟩, ⟨18, true, (322153/1000000)⟩, ⟨56, true, (65493/200000)⟩, ⟨49, true, (199819/500000)⟩, ⟨45, true, (21069/62500)⟩, ⟨148, true, (123227/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 41, 43, 45, 46, 47, 51, 52, 53, 55, 57, 59, 62, 63, 64, 65, 66, 68, 69, 70, 72, 84, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 81, [75, 7, 19, 51, 20, 6, 44], ⟨69, true, (21891/100000)⟩⟩, ⟨.polynomial 82, [75, 1, 32, 29, 10, 89, 38], ⟨356, true, (168211/1000000)⟩⟩, ⟨.polynomial 29, [14, 81, 48, 38, 29, 58, 63], ⟨346, true, (160823/1000000)⟩⟩, ⟨.polynomial 85, [96, 20, 26, 9, 28, 83, 72], ⟨126, true, (141863/1000000)⟩⟩, ⟨.polynomial 35, [57, 76, 82, 10, 28, 21, 71], ⟨146, true, (23157/125000)⟩⟩, ⟨.polynomial 102, [98, 46, 28, 93, 30, 61, 74], ⟨268, true, (122993/1000000)⟩⟩, ⟨.polynomial 110, [24, 94, 95, 46, 58, 78, 44], ⟨14, true, (192939/1000000)⟩⟩, ⟨.polynomial 103, [88, 12, 19, 86, 94, 42, 45], ⟨234, true, (149039/1000000)⟩⟩]
def state71 : List Endpoint := [⟨234, true, (149039/1000000)⟩, ⟨14, true, (192939/1000000)⟩, ⟨268, true, (122993/1000000)⟩, ⟨146, true, (23157/125000)⟩, ⟨126, true, (141863/1000000)⟩, ⟨346, true, (160823/1000000)⟩, ⟨356, true, (168211/1000000)⟩, ⟨69, true, (21891/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 104, [62, 87, 63, 43, 89, 51, 53], ⟨689, true, (1057/5000)⟩⟩, ⟨.polynomial 86, [23, 80, 59, 82, 37, 51, 68], ⟨79, true, (160387/1000000)⟩⟩, ⟨.polynomial 115, [96, 81, 57, 86, 22, 52, 72], ⟨148, true, (247793/1000000)⟩⟩, ⟨.polynomial 38, [37, 82, 66, 84, 24, 53, 70], ⟨379, true, (133803/1000000)⟩⟩, ⟨.polynomial 39, [63, 83, 86, 61, 102, 3, 70], ⟨67, true, (3561/25000)⟩⟩, ⟨.polynomial 105, [61, 4, 97, 59, 98, 28, 74], ⟨456, true, (158357/1000000)⟩⟩, ⟨.polynomial 87, [21, 1, 45], ⟨37, true, (182613/500000)⟩⟩, ⟨.polynomial 41, [18, 105, 19], ⟨45, true, (338773/1000000)⟩⟩]
def state72 : List Endpoint := [⟨45, true, (338773/1000000)⟩, ⟨37, true, (182613/500000)⟩, ⟨456, true, (158357/1000000)⟩, ⟨67, true, (3561/25000)⟩, ⟨379, true, (133803/1000000)⟩, ⟨148, true, (247793/1000000)⟩, ⟨79, true, (160387/1000000)⟩, ⟨689, true, (1057/5000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 106, [19, 6, 92], ⟨49, true, (50167/125000)⟩⟩, ⟨.polynomial 43, [107, 4, 91], ⟨56, true, (8211/25000)⟩⟩, ⟨.polynomial 88, [0, 85, 106], ⟨568, false, (91011/200000)⟩⟩, ⟨.polynomial 45, [25, 107, 91], ⟨18, true, (80769/250000)⟩⟩, ⟨.polynomial 107, [108, 19, 11], ⟨89, true, (52331/100000)⟩⟩, ⟨.polynomial 108, [106, 105, 7], ⟨245, true, (344357/1000000)⟩⟩, ⟨.polynomial 111, [18, 16, 94], ⟨128, true, (11183/31250)⟩⟩, ⟨.polynomial 112, [20, 103, 18], ⟨134, true, (439079/1000000)⟩⟩]
def state73 : List Endpoint := [⟨134, true, (439079/1000000)⟩, ⟨128, true, (11183/31250)⟩, ⟨245, true, (344357/1000000)⟩, ⟨89, true, (52331/100000)⟩, ⟨18, true, (80769/250000)⟩, ⟨568, false, (91011/200000)⟩, ⟨56, true, (8211/25000)⟩, ⟨49, true, (50167/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 89, [28, 101, 34], ⟨145, true, (288307/1000000)⟩⟩, ⟨.polynomial 56, [26, 101, 96], ⟨489, true, (353257/1000000)⟩⟩, ⟨.polynomial 90, [36, 100, 56], ⟨156, true, (344811/1000000)⟩⟩, ⟨.polynomial 109, [35, 100, 98], ⟨589, true, (359861/1000000)⟩⟩, ⟨.polynomial 57, [44, 67], ⟨59, true, (139857/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (711693/1000000)⟩⟩, ⟨.polynomial 60, [6], ⟨145, false, (560921/1000000)⟩⟩, ⟨.polynomial 61, [42], ⟨135, false, (434191/500000)⟩⟩]
def state74 : List Endpoint := [⟨135, false, (434191/500000)⟩, ⟨145, false, (560921/1000000)⟩, ⟨134, false, (711693/1000000)⟩, ⟨59, true, (139857/1000000)⟩, ⟨589, true, (359861/1000000)⟩, ⟨156, true, (344811/1000000)⟩, ⟨489, true, (353257/1000000)⟩, ⟨145, true, (288307/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨135, false, (434191/500000)⟩, ⟨145, false, (560921/1000000)⟩, ⟨134, false, (711693/1000000)⟩, ⟨59, true, (139857/1000000)⟩, ⟨589, true, (359861/1000000)⟩, ⟨156, true, (344811/1000000)⟩, ⟨489, true, (353257/1000000)⟩, ⟨128, true, (11183/31250)⟩, ⟨245, true, (344357/1000000)⟩, ⟨89, true, (52331/100000)⟩, ⟨18, true, (80769/250000)⟩, ⟨568, false, (91011/200000)⟩, ⟨56, true, (8211/25000)⟩, ⟨49, true, (50167/125000)⟩, ⟨45, true, (338773/1000000)⟩, ⟨37, true, (182613/500000)⟩, ⟨67, true, (3561/25000)⟩, ⟨379, true, (133803/1000000)⟩, ⟨148, true, (247793/1000000)⟩, ⟨234, true, (149039/1000000)⟩, ⟨14, true, (192939/1000000)⟩, ⟨268, true, (122993/1000000)⟩, ⟨126, true, (141863/1000000)⟩, ⟨356, true, (168211/1000000)⟩, ⟨69, true, (21891/100000)⟩, ⟨38, true, (52747/500000)⟩, ⟨478, true, (167257/1000000)⟩, ⟨279, true, (80581/500000)⟩, ⟨47, true, (147949/1000000)⟩, ⟨457, true, (3057/31250)⟩, ⟨36, true, (29199/250000)⟩, ⟨578, true, (173861/1000000)⟩, ⟨357, true, (76403/500000)⟩, ⟨345, true, (65809/500000)⟩, ⟨358, true, (36873/250000)⟩, ⟨15, true, (64969/500000)⟩, ⟨149, true, (310269/1000000)⟩, ⟨139, true, (194551/500000)⟩, ⟨247, true, (316401/1000000)⟩, ⟨237, true, (65543/200000)⟩, ⟨48, true, (343137/1000000)⟩, ⟨25, true, (418603/1000000)⟩, ⟨135, true, (8823/12500)⟩, ⟨249, true, (88121/125000)⟩, ⟨58, true, (741733/1000000)⟩, ⟨35, true, (8823/12500)⟩, ⟨167, true, (19291/125000)⟩, ⟨367, true, (10599/100000)⟩, ⟨137, true, (188601/500000)⟩, ⟨378, true, (151573/1000000)⟩, ⟨78, true, (78993/200000)⟩, ⟨56, false, (106307/200000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 43, 45, 46, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 61, [42], ⟨345, false, (3677/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 24, 13, 31, 87, 38, 73], ⟨169, true, (40791/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [68, 34, 89, 17, 37, 44], ⟨157, true, (19509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 35, 90, 18, 89, 40, 75], ⟨179, true, (124417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 51, 20, 34, 48, 38, 35], ⟨568, true, (12637/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 81, 29, 35, 45, 83, 11], ⟨468, true, (39399/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 82, 30, 36, 56, 55, 74], ⟨678, true, (142241/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [58, 78, 23, 94, 52, 30], ⟨357, true, (4779/31250)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (4779/31250)⟩, ⟨678, true, (142241/1000000)⟩, ⟨468, true, (39399/250000)⟩, ⟨568, true, (12637/50000)⟩, ⟨179, true, (124417/1000000)⟩, ⟨157, true, (19509/200000)⟩, ⟨169, true, (40791/200000)⟩, ⟨345, false, (3677/12500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [59, 79, 24, 95, 52, 3], ⟨578, true, (173997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [73, 4, 94, 21, 73], ⟨56, false, (106151/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [74, 5, 95, 22, 73, 14], ⟨689, false, (52109/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [75, 2, 61, 98, 75], ⟨78, false, (304749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 97, 28, 102, 51, 96], ⟨236, true, (128813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [73, 82, 34, 35, 51, 87, 39], ⟨467, true, (130639/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 83, 35, 36, 57, 50, 20], ⟨469, true, (180863/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [75, 84, 36, 37, 42, 11, 83], ⟨679, true, (21053/200000)⟩⟩]
def state76 : List Endpoint := [⟨679, true, (21053/200000)⟩, ⟨469, true, (180863/500000)⟩, ⟨467, true, (130639/1000000)⟩, ⟨236, true, (128813/1000000)⟩, ⟨78, false, (304749/500000)⟩, ⟨689, false, (52109/125000)⟩, ⟨56, false, (106151/200000)⟩, ⟨578, true, (173997/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 21, 93, 39, 15, 17], ⟨456, false, (197463/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 22, 94, 40, 17], ⟨156, false, (607171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 15, 66, 10, 108, 59, 107], ⟨27, true, (234433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 16, 67, 11, 18, 21], ⟨347, false, (28149/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 17, 94, 49, 60, 64, 30], ⟨78, true, (395977/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 89, 94, 47, 41, 31, 107], ⟨17, true, (27421/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 68, 93, 19, 56, 74, 75], ⟨378, true, (30361/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 91, 93, 14, 65, 75, 60], ⟨137, true, (377661/1000000)⟩⟩]
def state77 : List Endpoint := [⟨137, true, (377661/1000000)⟩, ⟨378, true, (30361/200000)⟩, ⟨17, true, (27421/200000)⟩, ⟨78, true, (395977/1000000)⟩, ⟨347, false, (28149/62500)⟩, ⟨27, true, (234433/1000000)⟩, ⟨156, false, (607171/1000000)⟩, ⟨456, false, (197463/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨137, true, (377661/1000000)⟩, ⟨378, true, (30361/200000)⟩, ⟨17, true, (27421/200000)⟩, ⟨78, true, (395977/1000000)⟩, ⟨347, false, (28149/62500)⟩, ⟨27, true, (234433/1000000)⟩, ⟨456, false, (197463/500000)⟩, ⟨679, true, (21053/200000)⟩, ⟨469, true, (180863/500000)⟩, ⟨467, true, (130639/1000000)⟩, ⟨236, true, (128813/1000000)⟩, ⟨78, false, (304749/500000)⟩, ⟨689, false, (52109/125000)⟩, ⟨56, false, (106151/200000)⟩, ⟨578, true, (173997/1000000)⟩, ⟨357, true, (4779/31250)⟩, ⟨678, true, (142241/1000000)⟩, ⟨468, true, (39399/250000)⟩, ⟨568, true, (12637/50000)⟩, ⟨179, true, (124417/1000000)⟩, ⟨157, true, (19509/200000)⟩, ⟨169, true, (40791/200000)⟩, ⟨345, false, (3677/12500)⟩, ⟨135, false, (434191/500000)⟩, ⟨134, false, (711693/1000000)⟩, ⟨59, true, (139857/1000000)⟩, ⟨156, true, (344811/1000000)⟩, ⟨489, true, (353257/1000000)⟩, ⟨128, true, (11183/31250)⟩, ⟨245, true, (344357/1000000)⟩, ⟨89, true, (52331/100000)⟩, ⟨18, true, (80769/250000)⟩, ⟨568, false, (91011/200000)⟩, ⟨56, true, (8211/25000)⟩, ⟨49, true, (50167/125000)⟩, ⟨45, true, (338773/1000000)⟩, ⟨379, true, (133803/1000000)⟩, ⟨148, true, (247793/1000000)⟩, ⟨234, true, (149039/1000000)⟩, ⟨268, true, (122993/1000000)⟩, ⟨356, true, (168211/1000000)⟩, ⟨38, true, (52747/500000)⟩, ⟨47, true, (147949/1000000)⟩, ⟨345, true, (65809/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 45, 47, 49, 52, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 60, 62, 14, 40, 45, 68], ⟨367, true, (26521/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 61, 63, 15, 27, 62, 22], ⟨167, true, (4837/31250)⟩⟩, ⟨.polynomial 62, [1, 65], ⟨35, true, (352967/500000)⟩⟩, ⟨.polynomial 0, [66, 19], ⟨58, true, (742091/1000000)⟩⟩, ⟨.polynomial 63, [75, 11], ⟨249, true, (141023/200000)⟩⟩, ⟨.polynomial 64, [4, 68], ⟨135, true, (352967/500000)⟩⟩, ⟨.polynomial 65, [11, 85, 78], ⟨25, true, (420433/1000000)⟩⟩, ⟨.polynomial 66, [87, 84, 24], ⟨48, true, (85899/250000)⟩⟩]
def state78 : List Endpoint := [⟨48, true, (85899/250000)⟩, ⟨25, true, (420433/1000000)⟩, ⟨135, true, (352967/500000)⟩, ⟨249, true, (141023/200000)⟩, ⟨58, true, (742091/1000000)⟩, ⟨35, true, (352967/500000)⟩, ⟨167, true, (4837/31250)⟩, ⟨367, true, (26521/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 69, [18, 81, 48], ⟨235, true, (48753/125000)⟩⟩, ⟨.polynomial 70, [19, 80, 8], ⟨237, true, (327897/1000000)⟩⟩, ⟨.polynomial 71, [84, 81, 19], ⟨247, true, (316639/1000000)⟩⟩, ⟨.polynomial 72, [82, 50, 27], ⟨278, true, (179117/500000)⟩⟩, ⟨.polynomial 73, [27, 48, 74], ⟨359, true, (379731/1000000)⟩⟩, ⟨.polynomial 75, [82, 81, 34], ⟨139, true, (77991/200000)⟩⟩, ⟨.polynomial 76, [80, 79, 33], ⟨149, true, (310417/1000000)⟩⟩, ⟨.polynomial 77, [35, 78, 13], ⟨156, true, (345329/1000000)⟩⟩]
def state79 : List Endpoint := [⟨156, true, (345329/1000000)⟩, ⟨149, true, (310417/1000000)⟩, ⟨139, true, (77991/200000)⟩, ⟨359, true, (379731/1000000)⟩, ⟨278, true, (179117/500000)⟩, ⟨247, true, (316639/1000000)⟩, ⟨237, true, (327897/1000000)⟩, ⟨235, true, (48753/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 95, [79, 78, 23], ⟨569, true, (58253/200000)⟩⟩, ⟨.polynomial 78, [31, 79, 77], ⟨589, true, (359997/1000000)⟩⟩, ⟨.polynomial 4, [100, 14, 11, 59, 76], ⟨28, true, (64671/500000)⟩⟩, ⟨.polynomial 6, [15, 97, 44, 50, 74], ⟨15, true, (13029/100000)⟩⟩, ⟨.polynomial 10, [63, 64, 90, 14, 44], ⟨358, true, (147927/1000000)⟩⟩, ⟨.polynomial 96, [59, 88, 50, 91, 43], ⟨248, true, (155989/1000000)⟩⟩, ⟨.polynomial 97, [19, 89, 57, 1, 78], ⟨345, true, (132077/1000000)⟩⟩, ⟨.polynomial 79, [3, 38, 102, 17, 81], ⟨157, true, (19527/200000)⟩⟩]
def state80 : List Endpoint := [⟨157, true, (19527/200000)⟩, ⟨345, true, (132077/1000000)⟩, ⟨248, true, (155989/1000000)⟩, ⟨358, true, (147927/1000000)⟩, ⟨15, true, (13029/100000)⟩, ⟨28, true, (64671/500000)⟩, ⟨589, true, (359997/1000000)⟩, ⟨569, true, (58253/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 117, [21, 87, 103, 64, 37], ⟨357, true, (153169/1000000)⟩⟩, ⟨.polynomial 98, [104, 43, 21, 88, 38], ⟨578, true, (43579/250000)⟩⟩, ⟨.polynomial 113, [59, 71, 103, 66, 58], ⟨36, true, (23487/200000)⟩⟩, ⟨.polynomial 20, [60, 88, 104, 11, 59], ⟨16, true, (68849/500000)⟩⟩, ⟨.polynomial 99, [102, 11, 101, 36, 34], ⟨269, true, (15377/100000)⟩⟩, ⟨.polynomial 100, [71, 101, 108, 18, 88], ⟨457, true, (98119/1000000)⟩⟩, ⟨.polynomial 114, [35, 96, 32, 19, 83], ⟨47, true, (148651/1000000)⟩⟩, ⟨.polynomial 118, [21, 96, 20, 67, 35], ⟨279, true, (10111/62500)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (10111/62500)⟩, ⟨47, true, (148651/1000000)⟩, ⟨457, true, (98119/1000000)⟩, ⟨269, true, (15377/100000)⟩, ⟨16, true, (68849/500000)⟩, ⟨36, true, (23487/200000)⟩, ⟨578, true, (43579/250000)⟩, ⟨357, true, (153169/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 21, [21, 92, 20, 97, 83], ⟨478, true, (33517/200000)⟩⟩, ⟨.polynomial 116, [14, 12, 29, 109, 87], ⟨38, true, (26417/250000)⟩⟩, ⟨.polynomial 81, [98, 7, 20, 67, 21, 6, 57], ⟨69, true, (220279/1000000)⟩⟩, ⟨.polynomial 82, [98, 1, 34, 31, 10, 112, 46], ⟨356, true, (10541/62500)⟩⟩, ⟨.polynomial 29, [14, 104, 63, 46, 31, 81, 86], ⟨346, true, (161043/1000000)⟩⟩, ⟨.polynomial 85, [119, 21, 28, 9, 30, 106, 95], ⟨126, true, (142523/1000000)⟩⟩, ⟨.polynomial 35, [73, 99, 105, 10, 30, 22, 94], ⟨146, true, (23241/125000)⟩⟩, ⟨.polynomial 102, [121, 57, 30, 116, 32, 84, 97], ⟨268, true, (123399/1000000)⟩⟩]
def state82 : List Endpoint := [⟨268, true, (123399/1000000)⟩, ⟨146, true, (23241/125000)⟩, ⟨126, true, (142523/1000000)⟩, ⟨346, true, (161043/1000000)⟩, ⟨356, true, (10541/62500)⟩, ⟨69, true, (220279/1000000)⟩, ⟨38, true, (26417/250000)⟩, ⟨478, true, (33517/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨268, true, (123399/1000000)⟩, ⟨146, true, (23241/125000)⟩, ⟨126, true, (142523/1000000)⟩, ⟨346, true, (161043/1000000)⟩, ⟨356, true, (10541/62500)⟩, ⟨69, true, (220279/1000000)⟩, ⟨38, true, (26417/250000)⟩, ⟨478, true, (33517/200000)⟩, ⟨279, true, (10111/62500)⟩, ⟨47, true, (148651/1000000)⟩, ⟨457, true, (98119/1000000)⟩, ⟨269, true, (15377/100000)⟩, ⟨16, true, (68849/500000)⟩, ⟨36, true, (23487/200000)⟩, ⟨578, true, (43579/250000)⟩, ⟨357, true, (153169/1000000)⟩, ⟨157, true, (19527/200000)⟩, ⟨345, true, (132077/1000000)⟩, ⟨248, true, (155989/1000000)⟩, ⟨358, true, (147927/1000000)⟩, ⟨15, true, (13029/100000)⟩, ⟨589, true, (359997/1000000)⟩, ⟨569, true, (58253/200000)⟩, ⟨149, true, (310417/1000000)⟩, ⟨139, true, (77991/200000)⟩, ⟨247, true, (316639/1000000)⟩, ⟨237, true, (327897/1000000)⟩, ⟨48, true, (85899/250000)⟩, ⟨25, true, (420433/1000000)⟩, ⟨135, true, (352967/500000)⟩, ⟨249, true, (141023/200000)⟩, ⟨58, true, (742091/1000000)⟩, ⟨35, true, (352967/500000)⟩, ⟨167, true, (4837/31250)⟩, ⟨367, true, (26521/250000)⟩, ⟨137, true, (377661/1000000)⟩, ⟨378, true, (30361/200000)⟩, ⟨78, true, (395977/1000000)⟩, ⟨469, true, (180863/500000)⟩, ⟨689, false, (52109/125000)⟩, ⟨56, false, (106151/200000)⟩, ⟨468, true, (39399/250000)⟩, ⟨179, true, (124417/1000000)⟩, ⟨169, true, (40791/200000)⟩, ⟨134, false, (711693/1000000)⟩, ⟨489, true, (353257/1000000)⟩, ⟨128, true, (11183/31250)⟩, ⟨245, true, (344357/1000000)⟩, ⟨89, true, (52331/100000)⟩, ⟨56, true, (8211/25000)⟩, ⟨49, true, (50167/125000)⟩, ⟨148, true, (247793/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 48, 52, 53, 57, 59, 61, 64, 67, 68, 69, 70, 73, 74, 77, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 110, [23, 85, 86, 41, 50, 69, 39], ⟨14, true, (193943/1000000)⟩⟩, ⟨.polynomial 103, [79, 12, 19, 77, 85, 39, 40], ⟨234, true, (149801/1000000)⟩⟩, ⟨.polynomial 104, [53, 78, 54, 40, 80, 45, 46], ⟨689, true, (212057/1000000)⟩⟩, ⟨.polynomial 115, [86, 71, 49, 76, 21, 45, 62], ⟨148, true, (248563/1000000)⟩⟩, ⟨.polynomial 38, [33, 72, 56, 74, 23, 46, 60], ⟨379, true, (8369/62500)⟩⟩, ⟨.polynomial 39, [54, 73, 76, 53, 92, 2, 60], ⟨67, true, (143069/1000000)⟩⟩, ⟨.polynomial 105, [53, 3, 87, 51, 88, 27, 64], ⟨456, true, (9937/62500)⟩⟩, ⟨.polynomial 87, [20, 1, 41], ⟨37, true, (91647/250000)⟩⟩]
def state83 : List Endpoint := [⟨37, true, (91647/250000)⟩, ⟨456, true, (9937/62500)⟩, ⟨67, true, (143069/1000000)⟩, ⟨379, true, (8369/62500)⟩, ⟨148, true, (248563/1000000)⟩, ⟨689, true, (212057/1000000)⟩, ⟨234, true, (149801/1000000)⟩, ⟨14, true, (193943/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 41, [17, 95, 18], ⟨45, true, (33977/100000)⟩⟩, ⟨.polynomial 43, [96, 3, 80], ⟨56, true, (329069/1000000)⟩⟩, ⟨.polynomial 88, [0, 74, 95], ⟨568, false, (227213/500000)⟩⟩, ⟨.polynomial 45, [23, 96, 80], ⟨18, true, (161849/500000)⟩⟩, ⟨.polynomial 107, [97, 17, 9], ⟨89, true, (65667/125000)⟩⟩, ⟨.polynomial 108, [95, 94, 6], ⟨245, true, (10781/31250)⟩⟩, ⟨.polynomial 111, [16, 14, 83], ⟨128, true, (179461/500000)⟩⟩, ⟨.polynomial 112, [18, 92, 16], ⟨134, true, (439971/1000000)⟩⟩]
def state84 : List Endpoint := [⟨134, true, (439971/1000000)⟩, ⟨128, true, (179461/500000)⟩, ⟨245, true, (10781/31250)⟩, ⟨89, true, (65667/125000)⟩, ⟨18, true, (161849/500000)⟩, ⟨568, false, (227213/500000)⟩, ⟨56, true, (329069/1000000)⟩, ⟨45, true, (33977/100000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 89, [26, 90, 32], ⟨145, true, (144377/500000)⟩⟩, ⟨.polynomial 56, [24, 90, 85], ⟨489, true, (70717/200000)⟩⟩, ⟨.polynomial 90, [34, 89, 51], ⟨156, true, (345419/1000000)⟩⟩, ⟨.polynomial 57, [41, 59], ⟨59, true, (2803/20000)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (355623/500000)⟩⟩, ⟨.polynomial 60, [5], ⟨145, false, (560029/1000000)⟩⟩, ⟨.polynomial 61, [39], ⟨135, false, (867923/1000000)⟩⟩, ⟨.polynomial 61, [52], ⟨345, false, (147033/500000)⟩⟩]
def state85 : List Endpoint := [⟨345, false, (147033/500000)⟩, ⟨135, false, (867923/1000000)⟩, ⟨145, false, (560029/1000000)⟩, ⟨134, false, (355623/500000)⟩, ⟨59, true, (2803/20000)⟩, ⟨156, true, (345419/1000000)⟩, ⟨489, true, (70717/200000)⟩, ⟨145, true, (144377/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 28, 14, 37, 110, 48, 96], ⟨169, true, (25561/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [91, 40, 112, 17, 45, 54], ⟨157, true, (97671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 41, 113, 18, 112, 50, 98], ⟨179, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [81, 61, 21, 40, 58, 46, 41], ⟨568, true, (126641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [93, 104, 33, 41, 55, 106, 10], ⟨468, true, (157893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [94, 105, 34, 42, 66, 65, 97], ⟨678, true, (142513/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [70, 101, 24, 117, 62, 34], ⟨357, true, (153247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [71, 102, 25, 118, 62, 3], ⟨578, true, (174411/1000000)⟩⟩]
def state86 : List Endpoint := [⟨578, true, (174411/1000000)⟩, ⟨357, true, (153247/1000000)⟩, ⟨678, true, (142513/1000000)⟩, ⟨468, true, (157893/1000000)⟩, ⟨568, true, (126641/500000)⟩, ⟨179, true, (31127/250000)⟩, ⟨157, true, (97671/1000000)⟩, ⟨169, true, (25561/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨578, true, (174411/1000000)⟩, ⟨357, true, (153247/1000000)⟩, ⟨678, true, (142513/1000000)⟩, ⟨468, true, (157893/1000000)⟩, ⟨568, true, (126641/500000)⟩, ⟨179, true, (31127/250000)⟩, ⟨157, true, (97671/1000000)⟩, ⟨169, true, (25561/125000)⟩, ⟨345, false, (147033/500000)⟩, ⟨135, false, (867923/1000000)⟩, ⟨145, false, (560029/1000000)⟩, ⟨134, false, (355623/500000)⟩, ⟨59, true, (2803/20000)⟩, ⟨156, true, (345419/1000000)⟩, ⟨489, true, (70717/200000)⟩, ⟨128, true, (179461/500000)⟩, ⟨245, true, (10781/31250)⟩, ⟨89, true, (65667/125000)⟩, ⟨18, true, (161849/500000)⟩, ⟨568, false, (227213/500000)⟩, ⟨56, true, (329069/1000000)⟩, ⟨45, true, (33977/100000)⟩, ⟨67, true, (143069/1000000)⟩, ⟨379, true, (8369/62500)⟩, ⟨148, true, (248563/1000000)⟩, ⟨234, true, (149801/1000000)⟩, ⟨14, true, (193943/1000000)⟩, ⟨268, true, (123399/1000000)⟩, ⟨126, true, (142523/1000000)⟩, ⟨356, true, (10541/62500)⟩, ⟨38, true, (26417/250000)⟩, ⟨478, true, (33517/200000)⟩, ⟨279, true, (10111/62500)⟩, ⟨47, true, (148651/1000000)⟩, ⟨457, true, (98119/1000000)⟩, ⟨345, true, (132077/1000000)⟩, ⟨358, true, (147927/1000000)⟩, ⟨149, true, (310417/1000000)⟩, ⟨139, true, (77991/200000)⟩, ⟨247, true, (316639/1000000)⟩, ⟨237, true, (327897/1000000)⟩, ⟨48, true, (85899/250000)⟩, ⟨25, true, (420433/1000000)⟩, ⟨135, true, (352967/500000)⟩, ⟨249, true, (141023/200000)⟩, ⟨58, true, (742091/1000000)⟩, ⟨167, true, (4837/31250)⟩, ⟨137, true, (377661/1000000)⟩, ⟨78, true, (395977/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 49, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 69, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [60, 4, 81, 20, 60], ⟨56, false, (530213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [61, 1, 49, 84, 61], ⟨78, false, (152271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 4, 83, 24, 88, 42, 82], ⟨236, true, (64433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [59, 68, 30, 31, 42, 73, 34], ⟨467, true, (6539/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [60, 69, 31, 32, 48, 41, 18], ⟨469, true, (361939/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [61, 70, 32, 33, 37, 10, 69], ⟨679, true, (52681/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 19, 79, 35, 15], ⟨156, false, (606267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 13, 54, 8, 93, 49, 92], ⟨27, true, (58869/250000)⟩⟩]
def state87 : List Endpoint := [⟨27, true, (58869/250000)⟩, ⟨156, false, (606267/1000000)⟩, ⟨679, true, (52681/500000)⟩, ⟨469, true, (361939/1000000)⟩, ⟨467, true, (6539/50000)⟩, ⟨236, true, (64433/500000)⟩, ⟨78, false, (152271/250000)⟩, ⟨56, false, (530213/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 14, 55, 9, 16, 19], ⟨347, false, (449679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 15, 79, 43, 50, 54, 27], ⟨78, true, (396647/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [64, 74, 79, 41, 36, 28, 92], ⟨17, true, (68661/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 57, 78, 17, 47, 60, 61], ⟨378, true, (30399/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 76, 78, 12, 55, 61, 50], ⟨137, true, (188971/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 77, 79, 13, 42, 63, 85], ⟨367, true, (106143/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [66, 78, 80, 14, 27, 79, 21], ⟨167, true, (77533/500000)⟩⟩, ⟨.polynomial 62, [1, 82], ⟨35, true, (705993/1000000)⟩⟩]
def state88 : List Endpoint := [⟨35, true, (705993/1000000)⟩, ⟨167, true, (77533/500000)⟩, ⟨367, true, (106143/1000000)⟩, ⟨137, true, (188971/500000)⟩, ⟨378, true, (30399/200000)⟩, ⟨17, true, (68661/500000)⟩, ⟨78, true, (396647/1000000)⟩, ⟨347, false, (449679/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 0, [83, 18], ⟨58, true, (742363/1000000)⟩⟩, ⟨.polynomial 63, [92, 11], ⟨249, true, (176303/250000)⟩⟩, ⟨.polynomial 64, [4, 85], ⟨135, true, (705993/1000000)⟩⟩, ⟨.polynomial 65, [11, 102, 95], ⟨25, true, (105369/250000)⟩⟩, ⟨.polynomial 66, [104, 101, 23], ⟨48, true, (343893/1000000)⟩⟩, ⟨.polynomial 69, [18, 98, 50], ⟨235, true, (195261/500000)⟩⟩, ⟨.polynomial 70, [19, 97, 8], ⟨237, true, (328009/1000000)⟩⟩, ⟨.polynomial 71, [101, 98, 19], ⟨247, true, (15839/50000)⟩⟩]
def state89 : List Endpoint := [⟨247, true, (15839/50000)⟩, ⟨237, true, (328009/1000000)⟩, ⟨235, true, (195261/500000)⟩, ⟨48, true, (343893/1000000)⟩, ⟨25, true, (105369/250000)⟩, ⟨135, true, (705993/1000000)⟩, ⟨249, true, (176303/250000)⟩, ⟨58, true, (742363/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 72, [99, 51, 26], ⟨278, true, (5608/15625)⟩⟩, ⟨.polynomial 73, [26, 48, 91], ⟨359, true, (380151/1000000)⟩⟩, ⟨.polynomial 75, [99, 98, 33], ⟨139, true, (48811/125000)⟩⟩, ⟨.polynomial 76, [97, 96, 32], ⟨149, true, (77627/250000)⟩⟩, ⟨.polynomial 77, [34, 95, 13], ⟨156, true, (345737/1000000)⟩⟩, ⟨.polynomial 95, [96, 95, 23], ⟨569, true, (145681/500000)⟩⟩, ⟨.polynomial 4, [116, 13, 10, 60, 92], ⟨28, true, (6479/50000)⟩⟩, ⟨.polynomial 6, [14, 113, 43, 49, 90], ⟨15, true, (65263/500000)⟩⟩]
def state90 : List Endpoint := [⟨15, true, (65263/500000)⟩, ⟨28, true, (6479/50000)⟩, ⟨569, true, (145681/500000)⟩, ⟨156, true, (345737/1000000)⟩, ⟨149, true, (77627/250000)⟩, ⟨139, true, (48811/125000)⟩, ⟨359, true, (380151/1000000)⟩, ⟨278, true, (5608/15625)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨15, true, (65263/500000)⟩, ⟨28, true, (6479/50000)⟩, ⟨569, true, (145681/500000)⟩, ⟨156, true, (345737/1000000)⟩, ⟨149, true, (77627/250000)⟩, ⟨139, true, (48811/125000)⟩, ⟨359, true, (380151/1000000)⟩, ⟨278, true, (5608/15625)⟩, ⟨247, true, (15839/50000)⟩, ⟨237, true, (328009/1000000)⟩, ⟨235, true, (195261/500000)⟩, ⟨48, true, (343893/1000000)⟩, ⟨25, true, (105369/250000)⟩, ⟨135, true, (705993/1000000)⟩, ⟨249, true, (176303/250000)⟩, ⟨58, true, (742363/1000000)⟩, ⟨35, true, (705993/1000000)⟩, ⟨167, true, (77533/500000)⟩, ⟨367, true, (106143/1000000)⟩, ⟨137, true, (188971/500000)⟩, ⟨378, true, (30399/200000)⟩, ⟨17, true, (68661/500000)⟩, ⟨78, true, (396647/1000000)⟩, ⟨347, false, (449679/1000000)⟩, ⟨27, true, (58869/250000)⟩, ⟨469, true, (361939/1000000)⟩, ⟨78, false, (152271/250000)⟩, ⟨56, false, (530213/1000000)⟩, ⟨357, true, (153247/1000000)⟩, ⟨568, true, (126641/500000)⟩, ⟨179, true, (31127/250000)⟩, ⟨169, true, (25561/125000)⟩, ⟨345, false, (147033/500000)⟩, ⟨135, false, (867923/1000000)⟩, ⟨134, false, (355623/500000)⟩, ⟨128, true, (179461/500000)⟩, ⟨245, true, (10781/31250)⟩, ⟨89, true, (65667/125000)⟩, ⟨18, true, (161849/500000)⟩, ⟨568, false, (227213/500000)⟩, ⟨56, true, (329069/1000000)⟩, ⟨45, true, (33977/100000)⟩, ⟨379, true, (8369/62500)⟩, ⟨148, true, (248563/1000000)⟩, ⟨234, true, (149801/1000000)⟩, ⟨356, true, (10541/62500)⟩, ⟨47, true, (148651/1000000)⟩, ⟨345, true, (132077/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨127, false, (110116755547403/251000000000000)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (110527197/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2389396955667/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31, 33, 36, 37, 39, 40, 41, 43, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 61, 65, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 10, [47, 48, 73, 13, 34], ⟨358, true, (74111/500000)⟩⟩, ⟨.polynomial 96, [45, 71, 37, 74, 33], ⟨248, true, (156481/1000000)⟩⟩, ⟨.polynomial 97, [18, 72, 43, 1, 61], ⟨345, true, (66183/500000)⟩⟩, ⟨.polynomial 79, [3, 31, 85, 16, 64], ⟨157, true, (9773/100000)⟩⟩, ⟨.polynomial 117, [20, 70, 86, 49, 31], ⟨357, true, (76707/500000)⟩⟩, ⟨.polynomial 98, [87, 34, 20, 71, 32], ⟨578, true, (174637/1000000)⟩⟩, ⟨.polynomial 113, [46, 55, 86, 51, 45], ⟨36, true, (14731/125000)⟩⟩, ⟨.polynomial 20, [47, 71, 87, 10, 46], ⟨16, true, (138101/1000000)⟩⟩]
def state91 : List Endpoint := [⟨16, true, (138101/1000000)⟩, ⟨36, true, (14731/125000)⟩, ⟨578, true, (174637/1000000)⟩, ⟨357, true, (76707/500000)⟩, ⟨157, true, (9773/100000)⟩, ⟨345, true, (66183/500000)⟩, ⟨248, true, (156481/1000000)⟩, ⟨358, true, (74111/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 100, [54, 83, 90, 16, 70], ⟨457, true, (98297/1000000)⟩⟩, ⟨.polynomial 114, [33, 78, 30, 17, 65], ⟨47, true, (9317/62500)⟩⟩, ⟨.polynomial 118, [19, 78, 18, 52, 33], ⟨279, true, (81083/500000)⟩⟩, ⟨.polynomial 21, [19, 74, 18, 79, 65], ⟨478, true, (41947/250000)⟩⟩, ⟨.polynomial 116, [13, 11, 27, 91, 69], ⟨38, true, (52893/500000)⟩⟩, ⟨.polynomial 81, [80, 6, 18, 53, 19, 5, 46], ⟨69, true, (221167/1000000)⟩⟩, ⟨.polynomial 82, [80, 1, 32, 29, 9, 94, 40], ⟨356, true, (33789/200000)⟩⟩, ⟨.polynomial 85, [100, 18, 25, 7, 27, 87, 76], ⟨126, true, (28587/200000)⟩⟩]
def state92 : List Endpoint := [⟨126, true, (28587/200000)⟩, ⟨356, true, (33789/200000)⟩, ⟨69, true, (221167/1000000)⟩, ⟨38, true, (52893/500000)⟩, ⟨478, true, (41947/250000)⟩, ⟨279, true, (81083/500000)⟩, ⟨47, true, (9317/62500)⟩, ⟨457, true, (98297/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 102, [101, 45, 26, 96, 28, 65, 77], ⟨268, true, (123647/1000000)⟩⟩, ⟨.polynomial 104, [60, 88, 65, 42, 90, 48, 51], ⟨689, true, (212451/1000000)⟩⟩, ⟨.polynomial 86, [18, 81, 56, 83, 33, 48, 70], ⟨79, true, (16093/100000)⟩⟩, ⟨.polynomial 115, [97, 82, 54, 87, 17, 49, 73], ⟨148, true, (249029/1000000)⟩⟩, ⟨.polynomial 38, [33, 83, 68, 85, 19, 50, 72], ⟨379, true, (133971/1000000)⟩⟩, ⟨.polynomial 39, [61, 84, 87, 58, 103, 3, 72], ⟨67, true, (143479/1000000)⟩⟩, ⟨.polynomial 87, [15, 0, 40], ⟨37, true, (36747/100000)⟩⟩, ⟨.polynomial 106, [13, 4, 91], ⟨49, true, (201501/500000)⟩⟩]
def state93 : List Endpoint := [⟨49, true, (201501/500000)⟩, ⟨37, true, (36747/100000)⟩, ⟨67, true, (143479/1000000)⟩, ⟨379, true, (133971/1000000)⟩, ⟨148, true, (249029/1000000)⟩, ⟨79, true, (16093/100000)⟩, ⟨689, true, (212451/1000000)⟩, ⟨268, true, (123647/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨49, true, (201501/500000)⟩, ⟨37, true, (36747/100000)⟩, ⟨67, true, (143479/1000000)⟩, ⟨379, true, (133971/1000000)⟩, ⟨148, true, (249029/1000000)⟩, ⟨689, true, (212451/1000000)⟩, ⟨268, true, (123647/1000000)⟩, ⟨126, true, (28587/200000)⟩, ⟨356, true, (33789/200000)⟩, ⟨69, true, (221167/1000000)⟩, ⟨38, true, (52893/500000)⟩, ⟨478, true, (41947/250000)⟩, ⟨279, true, (81083/500000)⟩, ⟨457, true, (98297/1000000)⟩, ⟨16, true, (138101/1000000)⟩, ⟨36, true, (14731/125000)⟩, ⟨578, true, (174637/1000000)⟩, ⟨357, true, (76707/500000)⟩, ⟨157, true, (9773/100000)⟩, ⟨345, true, (66183/500000)⟩, ⟨358, true, (74111/500000)⟩, ⟨15, true, (65263/500000)⟩, ⟨569, true, (145681/500000)⟩, ⟨149, true, (77627/250000)⟩, ⟨139, true, (48811/125000)⟩, ⟨247, true, (15839/50000)⟩, ⟨237, true, (328009/1000000)⟩, ⟨48, true, (343893/1000000)⟩, ⟨25, true, (105369/250000)⟩, ⟨135, true, (705993/1000000)⟩, ⟨249, true, (176303/250000)⟩, ⟨58, true, (742363/1000000)⟩, ⟨35, true, (705993/1000000)⟩, ⟨167, true, (77533/500000)⟩, ⟨367, true, (106143/1000000)⟩, ⟨137, true, (188971/500000)⟩, ⟨378, true, (30399/200000)⟩, ⟨78, true, (396647/1000000)⟩, ⟨56, false, (530213/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334750547/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 51, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 43, [69, 2, 55], ⟨56, true, (329479/1000000)⟩⟩, ⟨.polynomial 88, [0, 50, 68], ⟨568, false, (7094/15625)⟩⟩, ⟨.polynomial 45, [16, 69, 55], ⟨18, true, (324101/1000000)⟩⟩, ⟨.polynomial 107, [70, 12, 8], ⟨89, true, (263309/500000)⟩⟩, ⟨.polynomial 89, [17, 62, 22], ⟨145, true, (289027/1000000)⟩⟩, ⟨.polynomial 56, [16, 62, 57], ⟨489, true, (88447/250000)⟩⟩, ⟨.polynomial 90, [24, 61, 39], ⟨156, true, (86449/250000)⟩⟩, ⟨.polynomial 109, [23, 61, 59], ⟨589, true, (360637/1000000)⟩⟩]
def state94 : List Endpoint := [⟨589, true, (360637/1000000)⟩, ⟨156, true, (86449/250000)⟩, ⟨489, true, (88447/250000)⟩, ⟨145, true, (289027/1000000)⟩, ⟨89, true, (263309/500000)⟩, ⟨18, true, (324101/1000000)⟩, ⟨568, false, (7094/15625)⟩, ⟨56, true, (329479/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 57, [30, 46], ⟨59, true, (140351/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (710973/1000000)⟩⟩, ⟨.polynomial 61, [29], ⟨135, false, (433817/500000)⟩⟩, ⟨.polynomial 61, [40], ⟨345, false, (294007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 20, 11, 27, 80, 36, 68], ⟨169, true, (204827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 30, 82, 14, 34, 42], ⟨157, true, (19551/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 31, 83, 15, 82, 38, 70], ⟨179, true, (31141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [56, 49, 17, 30, 46, 35, 31], ⟨568, true, (253651/1000000)⟩⟩]
def state95 : List Endpoint := [⟨568, true, (253651/1000000)⟩, ⟨179, true, (31141/250000)⟩, ⟨157, true, (19551/200000)⟩, ⟨169, true, (204827/1000000)⟩, ⟨345, false, (294007/1000000)⟩, ⟨135, false, (433817/500000)⟩, ⟨134, false, (710973/1000000)⟩, ⟨59, true, (140351/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [66, 75, 25, 31, 43, 77, 10], ⟨468, true, (31617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [67, 76, 26, 32, 54, 53, 69], ⟨678, true, (142701/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 73, 20, 87, 50, 26], ⟨357, true, (30693/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [57, 74, 21, 88, 50, 3], ⟨578, true, (87351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [69, 4, 87, 19, 69], ⟨56, false, (132461/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [70, 5, 88, 20, 69, 13], ⟨689, false, (1663/4000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 2, 59, 91, 71], ⟨78, false, (608793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 90, 25, 95, 49, 89], ⟨236, true, (1289/10000)⟩⟩]
def state96 : List Endpoint := [⟨236, true, (1289/10000)⟩, ⟨78, false, (608793/1000000)⟩, ⟨689, false, (1663/4000)⟩, ⟨56, false, (132461/250000)⟩, ⟨578, true, (87351/500000)⟩, ⟨357, true, (30693/200000)⟩, ⟨678, true, (142701/1000000)⟩, ⟨468, true, (31617/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 77, 30, 31, 49, 82, 35], ⟨467, true, (32717/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [71, 78, 31, 32, 55, 48, 19], ⟨469, true, (362071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [72, 79, 32, 33, 38, 11, 78], ⟨679, true, (6589/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 13, 62, 8, 99, 55, 98], ⟨27, true, (59021/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 14, 63, 9, 16, 18], ⟨347, false, (449239/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 81, 83, 9, 37, 69, 88], ⟨367, true, (53091/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [72, 82, 84, 10, 23, 83, 17], ⟨167, true, (155249/1000000)⟩⟩, ⟨.polynomial 62, [1, 86], ⟨35, true, (44127/62500)⟩⟩]
def state97 : List Endpoint := [⟨35, true, (44127/62500)⟩, ⟨167, true, (155249/1000000)⟩, ⟨367, true, (53091/500000)⟩, ⟨347, false, (449239/1000000)⟩, ⟨27, true, (59021/250000)⟩, ⟨679, true, (6589/62500)⟩, ⟨469, true, (362071/1000000)⟩, ⟨467, true, (32717/250000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨35, true, (44127/62500)⟩, ⟨167, true, (155249/1000000)⟩, ⟨367, true, (53091/500000)⟩, ⟨347, false, (449239/1000000)⟩, ⟨27, true, (59021/250000)⟩, ⟨679, true, (6589/62500)⟩, ⟨469, true, (362071/1000000)⟩, ⟨467, true, (32717/250000)⟩, ⟨236, true, (1289/10000)⟩, ⟨78, false, (608793/1000000)⟩, ⟨689, false, (1663/4000)⟩, ⟨56, false, (132461/250000)⟩, ⟨357, true, (30693/200000)⟩, ⟨678, true, (142701/1000000)⟩, ⟨468, true, (31617/200000)⟩, ⟨568, true, (253651/1000000)⟩, ⟨179, true, (31141/250000)⟩, ⟨157, true, (19551/200000)⟩, ⟨169, true, (204827/1000000)⟩, ⟨134, false, (710973/1000000)⟩, ⟨59, true, (140351/1000000)⟩, ⟨89, true, (263309/500000)⟩, ⟨18, true, (324101/1000000)⟩, ⟨568, false, (7094/15625)⟩, ⟨56, true, (329479/1000000)⟩, ⟨49, true, (201501/500000)⟩, ⟨379, true, (133971/1000000)⟩, ⟨148, true, (249029/1000000)⟩, ⟨268, true, (123647/1000000)⟩, ⟨356, true, (33789/200000)⟩, ⟨38, true, (52893/500000)⟩, ⟨345, true, (66183/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨158, false, (52721730801/63001000000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨279, false, (94003271/251000000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨258, false, (26277503657/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 28, 29, 30, 31, 32, 35, 36, 38, 40, 42, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 0, [46, 13], ⟨58, true, (742551/1000000)⟩⟩, ⟨.polynomial 63, [54, 6], ⟨249, true, (352637/500000)⟩⟩, ⟨.polynomial 64, [4, 48], ⟨135, true, (44127/62500)⟩⟩, ⟨.polynomial 65, [7, 63, 57], ⟨25, true, (105521/250000)⟩⟩, ⟨.polynomial 66, [65, 62, 18], ⟨48, true, (68817/200000)⟩⟩, ⟨.polynomial 69, [13, 60, 34], ⟨235, true, (78169/200000)⟩⟩, ⟨.polynomial 70, [14, 59, 8], ⟨237, true, (164041/500000)⟩⟩, ⟨.polynomial 71, [63, 60, 14], ⟨247, true, (79217/250000)⟩⟩]
def state98 : List Endpoint := [⟨247, true, (79217/250000)⟩, ⟨237, true, (164041/500000)⟩, ⟨235, true, (78169/200000)⟩, ⟨48, true, (68817/200000)⟩, ⟨25, true, (105521/250000)⟩, ⟨135, true, (44127/62500)⟩, ⟨249, true, (352637/500000)⟩, ⟨58, true, (742551/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 72, [61, 36, 21], ⟨278, true, (89837/250000)⟩⟩, ⟨.polynomial 75, [60, 59, 27], ⟨139, true, (390827/1000000)⟩⟩, ⟨.polynomial 76, [59, 58, 26], ⟨149, true, (77641/250000)⟩⟩, ⟨.polynomial 77, [28, 57, 12], ⟨156, true, (86501/250000)⟩⟩, ⟨.polynomial 4, [75, 11, 8, 42, 54], ⟨28, true, (12973/100000)⟩⟩, ⟨.polynomial 6, [12, 72, 33, 35, 54], ⟨15, true, (26137/200000)⟩⟩, ⟨.polynomial 10, [45, 46, 66, 11, 33], ⟨358, true, (74203/500000)⟩⟩, ⟨.polynomial 79, [1, 27, 75, 12, 57], ⟨157, true, (48897/500000)⟩⟩]
def state99 : List Endpoint := [⟨157, true, (48897/500000)⟩, ⟨358, true, (74203/500000)⟩, ⟨15, true, (26137/200000)⟩, ⟨28, true, (12973/100000)⟩, ⟨156, true, (86501/250000)⟩, ⟨149, true, (77641/250000)⟩, ⟨139, true, (390827/1000000)⟩, ⟨278, true, (89837/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 117, [16, 62, 76, 45, 27], ⟨357, true, (76789/500000)⟩⟩, ⟨.polynomial 98, [77, 32, 16, 63, 28], ⟨578, true, (21857/125000)⟩⟩, ⟨.polynomial 113, [42, 51, 76, 47, 41], ⟨36, true, (118117/1000000)⟩⟩, ⟨.polynomial 20, [43, 63, 77, 7, 42], ⟨16, true, (34591/250000)⟩⟩, ⟨.polynomial 118, [13, 68, 12, 46, 23], ⟨279, true, (81207/500000)⟩⟩, ⟨.polynomial 21, [13, 64, 12, 69, 59], ⟨478, true, (83959/500000)⟩⟩, ⟨.polynomial 116, [9, 7, 21, 79, 62], ⟨38, true, (52931/500000)⟩⟩, ⟨.polynomial 82, [69, 0, 25, 22, 6, 81, 32], ⟨356, true, (169143/1000000)⟩⟩]
def state100 : List Endpoint := [⟨356, true, (169143/1000000)⟩, ⟨38, true, (52931/500000)⟩, ⟨478, true, (83959/500000)⟩, ⟨279, true, (81207/500000)⟩, ⟨16, true, (34591/250000)⟩, ⟨36, true, (118117/1000000)⟩, ⟨578, true, (21857/125000)⟩, ⟨357, true, (76789/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 85, [87, 12, 18, 4, 20, 75, 66], ⟨126, true, (35799/250000)⟩⟩, ⟨.polynomial 102, [88, 40, 19, 83, 21, 58, 67], ⟨268, true, (619/5000)⟩⟩, ⟨.polynomial 110, [15, 84, 85, 40, 51, 70, 36], ⟨14, true, (194981/1000000)⟩⟩, ⟨.polynomial 104, [54, 77, 59, 33, 79, 45, 46], ⟨689, true, (106347/500000)⟩⟩, ⟨.polynomial 38, [25, 71, 60, 73, 13, 44, 64], ⟨379, true, (33503/250000)⟩⟩, ⟨.polynomial 39, [53, 72, 75, 50, 89, 1, 64], ⟨67, true, (143739/1000000)⟩⟩, ⟨.polynomial 87, [11, 0, 32], ⟨37, true, (184019/500000)⟩⟩, ⟨.polynomial 45, [11, 89, 75], ⟨18, true, (81091/250000)⟩⟩]
def state101 : List Endpoint := [⟨18, true, (81091/250000)⟩, ⟨37, true, (184019/500000)⟩, ⟨67, true, (143739/1000000)⟩, ⟨379, true, (33503/250000)⟩, ⟨689, true, (106347/500000)⟩, ⟨14, true, (194981/1000000)⟩, ⟨268, true, (619/5000)⟩, ⟨126, true, (35799/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨18, true, (81091/250000)⟩, ⟨37, true, (184019/500000)⟩, ⟨67, true, (143739/1000000)⟩, ⟨379, true, (33503/250000)⟩, ⟨14, true, (194981/1000000)⟩, ⟨268, true, (619/5000)⟩, ⟨126, true, (35799/250000)⟩, ⟨356, true, (169143/1000000)⟩, ⟨478, true, (83959/500000)⟩, ⟨279, true, (81207/500000)⟩, ⟨36, true, (118117/1000000)⟩, ⟨578, true, (21857/125000)⟩, ⟨357, true, (76789/500000)⟩, ⟨157, true, (48897/500000)⟩, ⟨358, true, (74203/500000)⟩, ⟨15, true, (26137/200000)⟩, ⟨149, true, (77641/250000)⟩, ⟨139, true, (390827/1000000)⟩, ⟨237, true, (164041/500000)⟩, ⟨48, true, (68817/200000)⟩, ⟨135, true, (44127/62500)⟩, ⟨249, true, (352637/500000)⟩, ⟨58, true, (742551/1000000)⟩, ⟨167, true, (155249/1000000)⟩, ⟨367, true, (53091/500000)⟩, ⟨236, true, (1289/10000)⟩, ⟨56, false, (132461/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21782910067/31500500000)⟩, ⟨489, false, (87680761/126002000)⟩, ⟨128, false, (655101859/787512500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 25, 27, 29, 30, 31, 33, 34, 40, 43, 64, 65, 66, 67, 69, 71, 74, 75, 76, 77, 78, 79, 80, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 47, [25, 43, 7], ⟨235, true, (391043/1000000)⟩⟩, ⟨.polynomial 51, [43, 10, 37], ⟨259, true, (174207/500000)⟩⟩, ⟨.polynomial 54, [14, 5, 38], ⟨359, true, (38059/100000)⟩⟩, ⟨.polynomial 56, [11, 42, 37], ⟨489, true, (176959/500000)⟩⟩, ⟨.polynomial 90, [17, 41, 27], ⟨156, true, (346043/1000000)⟩⟩, ⟨.polynomial 61, [25], ⟨345, false, (18373/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [39, 18, 53, 7, 21, 26], ⟨157, true, (97811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 19, 54, 8, 53, 24, 45], ⟨179, true, (623/5000)⟩⟩]
def state102 : List Endpoint := [⟨179, true, (623/5000)⟩, ⟨157, true, (97811/1000000)⟩, ⟨345, false, (18373/62500)⟩, ⟨156, true, (346043/1000000)⟩, ⟨489, true, (176959/500000)⟩, ⟨359, true, (38059/100000)⟩, ⟨259, true, (174207/500000)⟩, ⟨235, true, (391043/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [37, 32, 10, 18, 30, 22, 19], ⟨568, true, (253891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [35, 46, 11, 56, 31, 0], ⟨578, true, (87449/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [42, 45, 15, 16, 31, 26, 6], ⟨469, true, (181077/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [43, 46, 16, 17, 20, 3, 45], ⟨679, true, (105463/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [43, 46, 51, 20, 16, 12, 58], ⟨17, true, (2751/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 47, 49, 3, 33, 40, 30], ⟨137, true, (189119/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 48, 50, 4, 21, 42, 54], ⟨367, true, (106209/1000000)⟩⟩]
def state103 : List Endpoint := [⟨367, true, (106209/1000000)⟩, ⟨137, true, (189119/500000)⟩, ⟨17, true, (2751/20000)⟩, ⟨679, true, (105463/1000000)⟩, ⟨469, true, (181077/500000)⟩, ⟨578, true, (87449/500000)⟩, ⟨568, true, (253891/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-68817/200000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-742551/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-81091/250000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-391043/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-352637/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-174207/500000),[])]
def factor6 : Polynomial := [((-44127/62500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-38059/100000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-44127/62500),[])]
def factor9 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-189119/500000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-97811/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-106209/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-105463/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-81207/500000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-181077/500000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-33503/250000),[])]
def factor19 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-77641/250000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-346043/1000000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-164041/500000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-2751/20000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (68817/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((68817/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (742551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((742551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (81091/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((81091/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (391043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((391043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (352637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((352637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (174207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((174207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (18373/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((18373/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (38059/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((38059/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (44127/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((44127/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (189119/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((189119/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (97811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((97811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (106209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((106209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (105463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((105463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (81207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((81207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (181077/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((181077/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (33503/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((33503/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (77641/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((77641/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (346043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((346043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (164041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((164041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (2751/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((2751/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126667/1000000),(250973/500000)), ((13341/100000),(463753/1000000)), ((536229/1000000),(86659/100000)), ((56171/125000),(411883/500000)), ((6373/12500),(86659/100000)), ((90167/200000),(411883/500000)), ((308627/1000000),(79743/125000)), ((219499/1000000),(547143/1000000)), ((157937/500000),(498021/1000000)), ((157027/250000),(161209/200000)), ((827753/1000000),1), ((126667/1000000),(390149/1000000)), ((13341/100000),(33227/100000)), ((804937/1000000),1)]

def box0 : Box := [((31/251),(552131/1000000)), ((31/251),(121363/250000)), ((128637/250000),(220/251)), ((431629/1000000),(220/251)), ((233003/500000),(220/251)), ((447869/1000000),(220/251)), ((145329/500000),(35161/50000)), ((43301/200000),(56949/100000)), ((6639/25000),(498021/1000000)), ((522851/1000000),(220/251)), ((818707/1000000),1), ((31/251),(205467/500000)), ((31/251),(505687/1000000)), ((754119/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(431629/1000000)⟩, ⟨1,10,true,(818707/1000000)⟩, ⟨1,11,false,(205467/500000)⟩, ⟨2,0,false,(552131/1000000)⟩, ⟨2,5,true,(447869/1000000)⟩, ⟨3,1,false,(121363/250000)⟩, ⟨3,2,true,(128637/250000)⟩, ⟨4,13,true,(754119/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(552131/1000000)), ((31/251),(121363/250000)), ((128637/250000),(220/251)), ((431629/1000000),(220/251)), ((495887/1000000),(220/251)), ((447869/1000000),(220/251)), ((145329/500000),(325593/500000)), ((43301/200000),(56949/100000)), ((6639/25000),(498021/1000000)), ((312463/500000),(835077/1000000)), ((818707/1000000),1), ((31/251),(205467/500000)), ((31/251),(53779/125000)), ((754119/1000000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(467507/1000000)⟩, ⟨6,4,true,(240783/500000)⟩, ⟨7,12,false,(99181/200000)⟩, ⟨8,4,true,(495887/1000000)⟩, ⟨9,9,true,(312463/500000)⟩, ⟨10,9,false,(835077/1000000)⟩, ⟨11,6,false,(325593/500000)⟩, ⟨12,12,false,(53779/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(552131/1000000)), ((31/251),(121363/250000)), ((128637/250000),(220/251)), ((44887/100000),(220/251)), ((495887/1000000),(220/251)), ((447869/1000000),(220/251)), ((37141/125000),(325593/500000)), ((43301/200000),(562351/1000000)), ((288249/1000000),(498021/1000000)), ((312463/500000),(81623/100000)), ((818707/1000000),1), ((31/251),(205467/500000)), ((31/251),(362637/1000000)), ((754119/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(285919/1000000)⟩, ⟨14,8,true,(288249/1000000)⟩, ⟨14,9,false,(81623/100000)⟩, ⟨15,6,true,(37141/125000)⟩, ⟨16,12,false,(408777/1000000)⟩, ⟨17,7,false,(562351/1000000)⟩, ⟨18,12,false,(362637/1000000)⟩, ⟨0,3,true,(44887/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(552131/1000000)), ((31/251),(474547/1000000)), ((525453/1000000),(220/251)), ((44887/100000),(220/251)), ((99347/200000),(220/251)), ((447869/1000000),(82631/100000)), ((37141/125000),(325593/500000)), ((43301/200000),(560549/1000000)), ((288249/1000000),(498021/1000000)), ((312463/500000),(81623/100000)), ((819131/1000000),1), ((31/251),(196807/500000)), ((31/251),(362637/1000000)), ((189639/250000),1)]
def cutGroup3 : List Cut := [⟨1,10,true,(819131/1000000)⟩, ⟨1,11,false,(196807/500000)⟩, ⟨6,4,true,(99347/200000)⟩, ⟨19,5,false,(82631/100000)⟩, ⟨19,13,true,(189639/250000)⟩, ⟨20,7,false,(560549/1000000)⟩, ⟨21,1,false,(474547/1000000)⟩, ⟨21,2,true,(525453/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(550117/1000000)), ((31/251),(474547/1000000)), ((525453/1000000),(220/251)), ((44887/100000),(82631/100000)), ((99347/200000),(220/251)), ((44887/100000),(82631/100000)), ((297311/1000000),(645183/1000000)), ((43301/200000),(560549/1000000)), ((7233/25000),(498021/1000000)), ((312463/500000),(813407/1000000)), ((819131/1000000),1), ((31/251),(196807/500000)), ((31/251),(358789/1000000)), ((189639/250000),1)]
def cutGroup4 : List Cut := [⟨22,0,false,(550117/1000000)⟩, ⟨10,9,false,(813407/1000000)⟩, ⟨11,6,false,(645183/1000000)⟩, ⟨14,8,true,(7233/25000)⟩, ⟨15,6,true,(297311/1000000)⟩, ⟨18,12,false,(358789/1000000)⟩, ⟨23,3,false,(82631/100000)⟩, ⟨23,5,true,(44887/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126471/1000000),(550117/1000000)), ((132887/1000000),(474547/1000000)), ((525453/1000000),(867673/1000000)), ((56171/125000),(82631/100000)), ((99347/200000),(867673/1000000)), ((44887/100000),(82631/100000)), ((297311/1000000),(645183/1000000)), ((43301/200000),(560549/1000000)), ((7233/25000),(498021/1000000)), ((312463/500000),(813407/1000000)), ((827753/1000000),1), ((31/251),(196807/500000)), ((132327/1000000),(358789/1000000)), ((189639/250000),1)]
def cutGroup5 : List Cut := [⟨24,2,false,(867673/1000000)⟩, ⟨25,4,false,(867673/1000000)⟩, ⟨26,12,true,(132327/1000000)⟩, ⟨27,1,true,(132327/1000000)⟩, ⟨28,0,true,(126471/1000000)⟩, ⟨29,1,true,(132887/1000000)⟩, ⟨0,3,true,(56171/125000)⟩, ⟨1,10,true,(827753/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126471/1000000),(250973/500000)), ((132887/1000000),(474547/1000000)), ((525453/1000000),(173419/200000)), ((56171/125000),(82631/100000)), ((508673/1000000),(867673/1000000)), ((90167/200000),(82631/100000)), ((297311/1000000),(645183/1000000)), ((43301/200000),(560549/1000000)), ((7233/25000),(498021/1000000)), ((312463/500000),(813407/1000000)), ((827753/1000000),1), ((126567/1000000),(390149/1000000)), ((132887/1000000),(358789/1000000)), ((804937/1000000),1)]
def cutGroup6 : List Cut := [⟨1,11,false,(390149/1000000)⟩, ⟨2,0,false,(250973/500000)⟩, ⟨2,5,true,(90167/200000)⟩, ⟨30,12,true,(132887/1000000)⟩, ⟨31,11,true,(126567/1000000)⟩, ⟨4,13,true,(804937/1000000)⟩, ⟨32,2,false,(173419/200000)⟩, ⟨6,4,true,(508673/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126471/1000000),(250973/500000)), ((132887/1000000),(463753/1000000)), ((536229/1000000),(173419/200000)), ((56171/125000),(82631/100000)), ((6373/12500),(867673/1000000)), ((90167/200000),(411883/500000)), ((297311/1000000),(79743/125000)), ((43301/200000),(555993/1000000)), ((7233/25000),(498021/1000000)), ((157027/250000),(25381/31250)), ((827753/1000000),1), ((126567/1000000),(390149/1000000)), ((132887/1000000),(358789/1000000)), ((804937/1000000),1)]
def cutGroup7 : List Cut := [⟨8,4,true,(6373/12500)⟩, ⟨19,5,false,(411883/500000)⟩, ⟨20,7,false,(555993/1000000)⟩, ⟨21,1,false,(463753/1000000)⟩, ⟨21,2,true,(536229/1000000)⟩, ⟨9,9,true,(157027/250000)⟩, ⟨10,9,false,(25381/31250)⟩, ⟨11,6,false,(79743/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126471/1000000),(250973/500000)), ((132887/1000000),(463753/1000000)), ((536229/1000000),(173419/200000)), ((56171/125000),(411883/500000)), ((6373/12500),(867673/1000000)), ((90167/200000),(411883/500000)), ((308627/1000000),(79743/125000)), ((219499/1000000),(547143/1000000)), ((157937/500000),(498021/1000000)), ((157027/250000),(161209/200000)), ((827753/1000000),1), ((126567/1000000),(390149/1000000)), ((132887/1000000),(33227/100000)), ((804937/1000000),1)]
def cutGroup8 : List Cut := [⟨12,8,true,(305887/1000000)⟩, ⟨14,8,true,(157937/500000)⟩, ⟨14,9,false,(161209/200000)⟩, ⟨33,7,true,(219499/1000000)⟩, ⟨15,6,true,(308627/1000000)⟩, ⟨17,7,false,(547143/1000000)⟩, ⟨18,12,false,(33227/100000)⟩, ⟨23,3,false,(411883/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨34,4,false,(173419/200000)⟩, ⟨35,0,true,(126667/1000000)⟩, ⟨36,11,true,(126667/1000000)⟩, ⟨24,2,false,(86659/100000)⟩, ⟨25,4,false,(86659/100000)⟩, ⟨26,12,true,(13341/100000)⟩, ⟨27,1,true,(13341/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_bounds p hbox hs hstate103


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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((22462914397/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-113101706951/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1705555911/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6962087477/100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-34936184891/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2243959/195312500))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-121978983347/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((25994204769/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4151426143/25000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((44435841409/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-53815421517/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-22002526307/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-32091676809/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-17217161221/250000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((29344831871/500000000000))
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

def seeds : List Endpoint := [⟨189, false, (8210953767/12500000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨149, false, (54965244009/100000000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨138, false, (591247989707/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨358, false, (474066641961/1000000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨134, false, (411883/500000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨129, false, (80895172339/200000000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (36659/50000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨18, false, (697099/1000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨56, false, (281248153353/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨38, false, (441997206487/1000000000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨28, false, (48703116223/100000000000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨25, false, (332977710401/500000000000)⟩, ⟨24, false, (32559549523/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (183476756741/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨289, true, (309651625161/1000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (4151426143/25000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (450154674349/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (13363506971/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (8210953767/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((8210953767/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (49969142307/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((49969142307/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (66633364377/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((66633364377/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (10376071839/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10376071839/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (39653425013/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((39653425013/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (54965244009/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((54965244009/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (55043628753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((55043628753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (294301247947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((294301247947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1564249607/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1564249607/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (591247989707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((591247989707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (106469346287/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((106469346287/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (474066641961/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((474066641961/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (86659/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((86659/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (411883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((411883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (86659/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((86659/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (364611/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((364611/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (80895172339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((80895172339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (76591715603/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((76591715603/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (101972152119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((101972152119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (81890874119/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((81890874119/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (411883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((411883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (36659/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((36659/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (36659/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((36659/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873333/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873333/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (368040930183/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((368040930183/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (697099/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((697099/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (873333/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((873333/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (281248153353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((281248153353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (9986366107/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((9986366107/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (441997206487/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((441997206487/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86659/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86659/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (48703116223/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((48703116223/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (391006472413/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((391006472413/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (332977710401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((332977710401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (32559549523/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((32559549523/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (183476756741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-183476756741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (15588687667/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-15588687667/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (44956371247/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-44956371247/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (13341/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13341/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (309651625161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-309651625161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (4151426143/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4151426143/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (450154674349/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-450154674349/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,7) true (13363506971/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-13363506971/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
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
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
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
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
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
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(1,[678]), (-1,[689]), (1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (8,7,9,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(1,[178]), (-1,[189]), (1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(1,[78]), (-1,[89]), (1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C100.terms (by
      have h := p.upper_area.2
      norm_num [C100.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [27, 44], ⟨678, false, (273483/1000000)⟩⟩, ⟨.polynomial 1, [97, 90, 76], ⟨25, true, (73227/250000)⟩⟩, ⟨.polynomial 2, [77, 75, 49], ⟨125, true, (352057/1000000)⟩⟩, ⟨.polynomial 3, [69, 58, 52], ⟨349, true, (435419/1000000)⟩⟩, ⟨.polynomial 4, [102, 95, 101, 99, 39], ⟨13, true, (109903/1000000)⟩⟩, ⟨.polynomial 5, [103, 93, 3, 99, 37], ⟨28, true, (13239/125000)⟩⟩, ⟨.polynomial 6, [101, 90, 100, 96, 33], ⟨36, true, (103613/1000000)⟩⟩, ⟨.polynomial 7, [95, 92, 94, 93, 31], ⟨15, true, (103613/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (103613/1000000)⟩, ⟨36, true, (103613/1000000)⟩, ⟨28, true, (13239/125000)⟩, ⟨13, true, (109903/1000000)⟩, ⟨349, true, (435419/1000000)⟩, ⟨125, true, (352057/1000000)⟩, ⟨25, true, (73227/250000)⟩, ⟨678, false, (273483/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 84, 87, 5, 29], ⟨126, true, (27031/250000)⟩⟩, ⟨.polynomial 9, [88, 83, 86, 85, 30], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [108, 73, 105, 91, 33], ⟨38, true, (49913/500000)⟩⟩, ⟨.polynomial 11, [79, 70, 76, 75, 24], ⟨358, true, (61767/500000)⟩⟩, ⟨.polynomial 12, [78, 71, 77, 72, 25], ⟨378, true, (115973/1000000)⟩⟩, ⟨.polynomial 13, [78, 71, 9, 72, 26], ⟨389, true, (178969/1000000)⟩⟩, ⟨.polynomial 14, [78, 70, 76, 75, 22], ⟨356, true, (7231/50000)⟩⟩, ⟨.polynomial 15, [110, 59, 104, 0, 43], ⟨357, true, (34663/250000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (34663/250000)⟩, ⟨356, true, (7231/50000)⟩, ⟨389, true, (178969/1000000)⟩, ⟨378, true, (115973/1000000)⟩, ⟨358, true, (61767/500000)⟩, ⟨38, true, (49913/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (27031/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [106, 4, 104, 1, 48], ⟨568, true, (155589/1000000)⟩⟩, ⟨.polynomial 17, [9, 58, 105, 62, 20], ⟨59, true, (56289/500000)⟩⟩, ⟨.polynomial 18, [107, 1, 106, 62, 46], ⟨578, true, (70233/500000)⟩⟩, ⟨.polynomial 19, [116, 69, 104, 99, 35], ⟨14, true, (41913/250000)⟩⟩, ⟨.polynomial 20, [15, 65, 105, 84, 28], ⟨15, true, (59743/500000)⟩⟩, ⟨.polynomial 21, [99, 58, 91, 70, 36], ⟨478, true, (142327/1000000)⟩⟩, ⟨.polynomial 22, [99, 59, 91, 71, 26], ⟨279, true, (147117/1000000)⟩⟩, ⟨.polynomial 23, [10, 5, 60, 118, 9, 112, 50], ⟨379, true, (10791/100000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (10791/100000)⟩, ⟨279, true, (147117/1000000)⟩, ⟨478, true, (142327/1000000)⟩, ⟨15, true, (59743/500000)⟩, ⟨14, true, (41913/250000)⟩, ⟨578, true, (70233/500000)⟩, ⟨59, true, (56289/500000)⟩, ⟨568, true, (155589/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 13, 82, 112, 86, 110, 36], ⟨89, true, (323971/1000000)⟩⟩, ⟨.polynomial 25, [65, 23, 109, 22, 111, 101, 44], ⟨16, true, (10493/100000)⟩⟩, ⟨.polynomial 26, [6, 11, 0, 94, 119, 90, 58], ⟨146, true, (11861/100000)⟩⟩, ⟨.polynomial 27, [117, 85, 70, 22, 9, 88, 39], ⟨69, true, (137289/1000000)⟩⟩, ⟨.polynomial 28, [121, 14, 112, 24, 120, 84, 58], ⟨468, true, (51999/500000)⟩⟩, ⟨.polynomial 29, [108, 5, 101, 25, 107, 85, 51], ⟨467, true, (26077/250000)⟩⟩, ⟨.polynomial 30, [28, 81, 105, 10, 119, 110, 36], ⟨27, true, (153871/1000000)⟩⟩, ⟨.polynomial 31, [121, 82, 75, 11, 120, 4, 37], ⟨67, true, (5969/62500)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (5969/62500)⟩, ⟨27, true, (153871/1000000)⟩, ⟨467, true, (26077/250000)⟩, ⟨468, true, (51999/500000)⟩, ⟨69, true, (137289/1000000)⟩, ⟨146, true, (11861/100000)⟩, ⟨16, true, (10493/100000)⟩, ⟨89, true, (323971/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 10, 118, 85, 120, 83, 35], ⟨47, true, (64749/500000)⟩⟩, ⟨.polynomial 33, [18, 118, 123, 91, 26, 78, 65], ⟨169, true, (7279/62500)⟩⟩, ⟨.polynomial 34, [22, 2, 122, 91, 23, 78, 66], ⟨678, true, (19761/200000)⟩⟩, ⟨.polynomial 35, [81, 91, 94, 78, 23, 1, 47], ⟨689, true, (145807/1000000)⟩⟩, ⟨.polynomial 36, [103, 73, 95, 85, 101, 75, 43], ⟨148, true, (8113/31250)⟩⟩, ⟨.polynomial 37, [101, 74, 96, 79, 25, 76, 40], ⟨379, true, (122851/1000000)⟩⟩, ⟨.polynomial 38, [128, 75, 82, 13, 127, 2, 40], ⟨67, true, (52253/500000)⟩⟩, ⟨.polynomial 39, [8, 128, 114], ⟨25, true, (339871/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (339871/1000000)⟩, ⟨67, true, (52253/500000)⟩, ⟨379, true, (122851/1000000)⟩, ⟨148, true, (8113/31250)⟩, ⟨689, true, (145807/1000000)⟩, ⟨678, true, (19761/200000)⟩, ⟨169, true, (7279/62500)⟩, ⟨47, true, (64749/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (339871/1000000)⟩, ⟨67, true, (52253/500000)⟩, ⟨379, true, (122851/1000000)⟩, ⟨148, true, (8113/31250)⟩, ⟨689, true, (145807/1000000)⟩, ⟨678, true, (19761/200000)⟩, ⟨169, true, (7279/62500)⟩, ⟨47, true, (64749/500000)⟩, ⟨27, true, (153871/1000000)⟩, ⟨467, true, (26077/250000)⟩, ⟨468, true, (51999/500000)⟩, ⟨69, true, (137289/1000000)⟩, ⟨16, true, (10493/100000)⟩, ⟨279, true, (147117/1000000)⟩, ⟨478, true, (142327/1000000)⟩, ⟨15, true, (59743/500000)⟩, ⟨14, true, (41913/250000)⟩, ⟨578, true, (70233/500000)⟩, ⟨357, true, (34663/250000)⟩, ⟨356, true, (7231/50000)⟩, ⟨358, true, (61767/500000)⟩, ⟨38, true, (49913/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (27031/250000)⟩, ⟨36, true, (103613/1000000)⟩, ⟨28, true, (13239/125000)⟩, ⟨678, false, (273483/1000000)⟩, ⟨189, false, (8210953767/12500000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨149, false, (54965244009/100000000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨138, false, (591247989707/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨358, false, (474066641961/1000000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (36659/50000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨18, false, (697099/1000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨56, false, (281248153353/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨38, false, (441997206487/1000000000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨28, false, (48703116223/100000000000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨25, false, (332977710401/500000000000)⟩, ⟨24, false, (32559549523/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 24, 25, 28, 29, 30, 31, 33, 34, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 104, 105, 106, 107, 108, 111, 112, 115, 116, 117, 119, 121, 122, 123, 124, 125, 128, 129, 133, 135, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [24, 1, 77], ⟨37, true, (301119/1000000)⟩⟩, ⟨.polynomial 41, [8, 99, 75], ⟨45, true, (157749/500000)⟩⟩, ⟨.polynomial 42, [101, 97, 12], ⟨48, true, (144999/500000)⟩⟩, ⟨.polynomial 43, [101, 4, 70], ⟨56, true, (145253/500000)⟩⟩, ⟨.polynomial 44, [16, 99, 68], ⟨18, true, (29093/100000)⟩⟩, ⟨.polynomial 45, [6, 100, 10], ⟨78, true, (296311/1000000)⟩⟩, ⟨.polynomial 46, [100, 95, 25], ⟨235, true, (16531/50000)⟩⟩, ⟨.polynomial 47, [95, 20, 72], ⟨259, true, (333117/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (333117/1000000)⟩, ⟨235, true, (16531/50000)⟩, ⟨78, true, (296311/1000000)⟩, ⟨18, true, (29093/100000)⟩, ⟨56, true, (145253/500000)⟩, ⟨48, true, (144999/500000)⟩, ⟨45, true, (157749/500000)⟩, ⟨37, true, (301119/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [95, 94, 13], ⟨278, true, (56961/200000)⟩⟩, ⟨.polynomial 49, [27, 11, 74], ⟨359, true, (354503/1000000)⟩⟩, ⟨.polynomial 50, [90, 86, 16], ⟨139, true, (4726/15625)⟩⟩, ⟨.polynomial 51, [20, 81, 74], ⟨469, true, (72577/250000)⟩⟩, ⟨.polynomial 52, [26, 82, 74], ⟨489, true, (328327/1000000)⟩⟩, ⟨.polynomial 53, [30, 78, 75], ⟨589, true, (163233/500000)⟩⟩, ⟨.polynomial 54, [9, 50], ⟨13, true, (24557/200000)⟩⟩, ⟨.polynomial 55, [3, 47], ⟨146, true, (134327/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (134327/1000000)⟩, ⟨13, true, (24557/200000)⟩, ⟨589, true, (163233/500000)⟩, ⟨489, true, (328327/1000000)⟩, ⟨469, true, (72577/250000)⟩, ⟨139, true, (4726/15625)⟩, ⟨359, true, (354503/1000000)⟩, ⟨278, true, (56961/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [82, 69], ⟨59, true, (125591/1000000)⟩⟩, ⟨.polynomial 57, [95, 54], ⟨378, true, (66907/500000)⟩⟩, ⟨.polynomial 58, [93], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [79, 107, 117, 27, 121, 76], ⟨37, false, (305783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [80, 108, 118, 28, 45, 72], ⟨78, false, (614623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [81, 109, 119, 29, 82, 67], ⟨247, false, (588223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [82, 110, 120, 30, 80, 66], ⟨278, false, (658203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 111, 121, 31, 123, 16], ⟨357, true, (143087/1000000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (143087/1000000)⟩, ⟨278, false, (658203/1000000)⟩, ⟨247, false, (588223/1000000)⟩, ⟨78, false, (614623/1000000)⟩, ⟨37, false, (305783/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (66907/500000)⟩, ⟨59, true, (125591/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 43, 20, 48, 120, 13, 92], ⟨169, true, (81609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 1, 123, 24, 40, 106], ⟨157, true, (94207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [81, 102, 37, 50, 123, 46, 12], ⟨568, true, (10813/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 103, 38, 51, 21, 9, 89], ⟨678, true, (773/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [82, 102, 126, 35, 124, 99, 96], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [82, 96, 30, 127, 126, 2], ⟨578, true, (150497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 3, 125, 26, 130, 51], ⟨36, true, (107109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [83, 4, 126, 27, 46, 26], ⟨16, true, (109499/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (109499/1000000)⟩, ⟨36, true, (107109/1000000)⟩, ⟨578, true, (150497/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨678, true, (773/6250)⟩, ⟨568, true, (10813/50000)⟩, ⟨157, true, (94207/1000000)⟩, ⟨169, true, (81609/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [84, 5, 127, 28, 88, 70], ⟨368, false, (19277/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [84, 97, 128, 1, 31, 108, 106], ⟨456, true, (147497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [85, 98, 129, 2, 41, 106, 48], ⟨467, true, (105617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 7, 130, 36, 137, 128, 127], ⟨236, true, (15143/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [83, 112, 58, 0, 27, 18, 98], ⟨678, true, (124629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [83, 3, 126, 128, 127, 29], ⟨269, true, (138437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 22, 61, 129, 130, 120, 116], ⟨368, true, (56999/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [17, 4, 126, 130, 80, 109], ⟨679, false, (46923/200000)⟩⟩]
def state9 : List Endpoint := [⟨679, false, (46923/200000)⟩, ⟨368, true, (56999/500000)⟩, ⟨269, true, (138437/1000000)⟩, ⟨678, true, (124629/1000000)⟩, ⟨236, true, (15143/125000)⟩, ⟨467, true, (105617/1000000)⟩, ⟨456, true, (147497/1000000)⟩, ⟨368, false, (19277/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨679, false, (46923/200000)⟩, ⟨368, true, (56999/500000)⟩, ⟨269, true, (138437/1000000)⟩, ⟨678, true, (124629/1000000)⟩, ⟨236, true, (15143/125000)⟩, ⟨368, false, (19277/62500)⟩, ⟨36, true, (107109/1000000)⟩, ⟨578, true, (150497/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨157, true, (94207/1000000)⟩, ⟨169, true, (81609/500000)⟩, ⟨357, true, (143087/1000000)⟩, ⟨278, false, (658203/1000000)⟩, ⟨37, false, (305783/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (125591/1000000)⟩, ⟨13, true, (24557/200000)⟩, ⟨489, true, (328327/1000000)⟩, ⟨139, true, (4726/15625)⟩, ⟨359, true, (354503/1000000)⟩, ⟨18, true, (29093/100000)⟩, ⟨56, true, (145253/500000)⟩, ⟨48, true, (144999/500000)⟩, ⟨45, true, (157749/500000)⟩, ⟨25, true, (339871/1000000)⟩, ⟨379, true, (122851/1000000)⟩, ⟨148, true, (8113/31250)⟩, ⟨689, true, (145807/1000000)⟩, ⟨47, true, (64749/500000)⟩, ⟨279, true, (147117/1000000)⟩, ⟨478, true, (142327/1000000)⟩, ⟨14, true, (41913/250000)⟩, ⟨358, true, (61767/500000)⟩, ⟨38, true, (49913/500000)⟩, ⟨126, true, (27031/250000)⟩, ⟨678, false, (273483/1000000)⟩, ⟨189, false, (8210953767/12500000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨138, false, (591247989707/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨18, false, (697099/1000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨25, false, (332977710401/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 9, 10, 11, 14, 15, 16, 17, 20, 21, 23, 25, 27, 29, 30, 35, 36, 37, 38, 40, 42, 43, 44, 47, 53, 54, 56, 60, 61, 63, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 97, 99, 100, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 136, 137, 138, 139, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [49, 65, 84, 34, 88, 71, 17], ⟨469, true, (168177/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [50, 66, 85, 35, 30, 9, 65], ⟨679, true, (20523/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 29, 4, 86, 98, 22, 94], ⟨16, true, (124619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 12, 80, 14, 100, 27, 99], ⟨27, true, (539/3125)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [48, 69, 5, 82, 85, 76, 34], ⟨467, true, (62681/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 15, 80, 83, 84, 24], ⟨356, true, (77921/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [49, 16, 81, 84, 86, 32, 23], ⟨468, true, (76371/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 16, 79, 81, 102, 28, 4], ⟨67, true, (2058/15625)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (2058/15625)⟩, ⟨468, true, (76371/500000)⟩, ⟨356, true, (77921/500000)⟩, ⟨467, true, (62681/500000)⟩, ⟨27, true, (539/3125)⟩, ⟨16, true, (124619/1000000)⟩, ⟨679, true, (20523/200000)⟩, ⟨469, true, (168177/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 17, 80, 82, 30, 101, 28], ⟨78, true, (179207/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [49, 73, 79, 39, 40, 29, 101], ⟨17, true, (26591/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 74, 76, 17, 89, 86, 28], ⟨137, true, (17111/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 75, 77, 18, 5, 12, 86], ⟨367, true, (104701/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 76, 78, 19, 81, 77, 22], ⟨167, true, (134819/1000000)⟩⟩, ⟨.polynomial 59, [1, 80], ⟨35, true, (704551/1000000)⟩⟩, ⟨.polynomial 0, [81, 17], ⟨58, true, (724479/1000000)⟩⟩, ⟨.polynomial 60, [100, 13], ⟨249, true, (140493/200000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (140493/200000)⟩, ⟨58, true, (724479/1000000)⟩, ⟨35, true, (704551/1000000)⟩, ⟨167, true, (134819/1000000)⟩, ⟨367, true, (104701/1000000)⟩, ⟨137, true, (17111/50000)⟩, ⟨17, true, (26591/200000)⟩, ⟨78, true, (179207/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [4, 83], ⟨135, true, (704551/1000000)⟩⟩, ⟨.polynomial 1, [13, 111, 103], ⟨25, true, (4481/12500)⟩⟩, ⟨.polynomial 62, [24, 10, 6], ⟨37, true, (171761/500000)⟩⟩, ⟨.polynomial 63, [114, 110, 12], ⟨48, true, (169371/500000)⟩⟩, ⟨.polynomial 64, [114, 12, 87], ⟨56, true, (19857/62500)⟩⟩, ⟨.polynomial 65, [79, 0, 112], ⟨568, false, (462621/1000000)⟩⟩, ⟨.polynomial 66, [19, 113, 87], ⟨18, true, (310619/1000000)⟩⟩, ⟨.polynomial 67, [27, 110, 17], ⟨235, true, (184993/500000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (184993/500000)⟩, ⟨18, true, (310619/1000000)⟩, ⟨568, false, (462621/1000000)⟩, ⟨56, true, (19857/62500)⟩, ⟨48, true, (169371/500000)⟩, ⟨37, true, (171761/500000)⟩, ⟨25, true, (4481/12500)⟩, ⟨135, true, (704551/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [28, 109, 12], ⟨237, true, (63769/200000)⟩⟩, ⟨.polynomial 69, [114, 110, 20], ⟨247, true, (155681/500000)⟩⟩, ⟨.polynomial 70, [111, 110, 29], ⟨278, true, (310629/1000000)⟩⟩, ⟨.polynomial 71, [111, 29, 54], ⟨289, true, (94311/250000)⟩⟩, ⟨.polynomial 72, [39, 53, 94], ⟨359, true, (179469/500000)⟩⟩, ⟨.polynomial 73, [107, 30, 94], ⟨138, true, (149999/500000)⟩⟩, ⟨.polynomial 74, [108, 105, 40], ⟨139, true, (174609/500000)⟩⟩, ⟨.polynomial 75, [103, 101, 39], ⟨149, true, (304069/1000000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨139, true, (174609/500000)⟩, ⟨138, true, (149999/500000)⟩, ⟨359, true, (179469/500000)⟩, ⟨289, true, (94311/250000)⟩, ⟨278, true, (310629/1000000)⟩, ⟨247, true, (155681/500000)⟩, ⟨237, true, (63769/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨139, true, (174609/500000)⟩, ⟨138, true, (149999/500000)⟩, ⟨359, true, (179469/500000)⟩, ⟨289, true, (94311/250000)⟩, ⟨278, true, (310629/1000000)⟩, ⟨247, true, (155681/500000)⟩, ⟨237, true, (63769/200000)⟩, ⟨235, true, (184993/500000)⟩, ⟨18, true, (310619/1000000)⟩, ⟨568, false, (462621/1000000)⟩, ⟨56, true, (19857/62500)⟩, ⟨48, true, (169371/500000)⟩, ⟨37, true, (171761/500000)⟩, ⟨25, true, (4481/12500)⟩, ⟨135, true, (704551/1000000)⟩, ⟨249, true, (140493/200000)⟩, ⟨58, true, (724479/1000000)⟩, ⟨35, true, (704551/1000000)⟩, ⟨167, true, (134819/1000000)⟩, ⟨367, true, (104701/1000000)⟩, ⟨137, true, (17111/50000)⟩, ⟨17, true, (26591/200000)⟩, ⟨78, true, (179207/500000)⟩, ⟨27, true, (539/3125)⟩, ⟨679, true, (20523/200000)⟩, ⟨469, true, (168177/500000)⟩, ⟨679, false, (46923/200000)⟩, ⟨368, true, (56999/500000)⟩, ⟨368, false, (19277/62500)⟩, ⟨179, true, (118069/1000000)⟩, ⟨157, true, (94207/1000000)⟩, ⟨169, true, (81609/500000)⟩, ⟨357, true, (143087/1000000)⟩, ⟨278, false, (658203/1000000)⟩, ⟨37, false, (305783/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (125591/1000000)⟩, ⟨13, true, (24557/200000)⟩, ⟨45, true, (157749/500000)⟩, ⟨148, true, (8113/31250)⟩, ⟨47, true, (64749/500000)⟩, ⟨358, true, (61767/500000)⟩, ⟨38, true, (49913/500000)⟩, ⟨678, false, (273483/1000000)⟩, ⟨189, false, (8210953767/12500000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨18, false, (697099/1000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨25, false, (332977710401/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 30, 31, 32, 33, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 55, 58, 60, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 110, 112, 113, 114, 115, 117, 118, 119, 121, 122, 123, 124, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [31, 75, 19], ⟨156, true, (161013/500000)⟩⟩, ⟨.polynomial 77, [76, 75, 26], ⟨569, true, (57723/200000)⟩⟩, ⟨.polynomial 6, [20, 93, 45, 13, 68], ⟨36, true, (55671/500000)⟩⟩, ⟨.polynomial 7, [20, 95, 40, 12, 66], ⟨15, true, (121817/1000000)⟩⟩, ⟨.polynomial 10, [100, 46, 22, 94, 66], ⟨38, true, (52519/500000)⟩⟩, ⟨.polynomial 11, [90, 7, 87, 20, 41], ⟨358, true, (36597/250000)⟩⟩, ⟨.polynomial 12, [89, 8, 88, 27, 42], ⟨378, true, (147921/1000000)⟩⟩, ⟨.polynomial 78, [22, 27, 40, 88, 60], ⟨356, true, (81783/500000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (81783/500000)⟩, ⟨378, true, (147921/1000000)⟩, ⟨358, true, (36597/250000)⟩, ⟨38, true, (52519/500000)⟩, ⟨15, true, (121817/1000000)⟩, ⟨36, true, (55671/500000)⟩, ⟨569, true, (57723/200000)⟩, ⟨156, true, (161013/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [26, 95, 101, 16, 79], ⟨357, true, (75029/500000)⟩⟩, ⟨.polynomial 80, [5, 0, 102, 24, 78], ⟨157, true, (1511/15625)⟩⟩, ⟨.polynomial 20, [48, 86, 102, 25, 62], ⟨15, true, (122969/1000000)⟩⟩, ⟨.polynomial 81, [20, 11, 103, 51, 56], ⟨14, true, (90271/500000)⟩⟩, ⟨.polynomial 82, [23, 85, 103, 11, 22], ⟨16, true, (25721/200000)⟩⟩, ⟨.polynomial 83, [26, 100, 106, 20, 83], ⟨357, true, (78771/500000)⟩⟩, ⟨.polynomial 84, [55, 101, 107, 20, 84], ⟨457, true, (104857/1000000)⟩⟩, ⟨.polynomial 21, [21, 87, 20, 92, 71], ⟨478, true, (19831/125000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (19831/125000)⟩, ⟨457, true, (104857/1000000)⟩, ⟨357, true, (78771/500000)⟩, ⟨16, true, (25721/200000)⟩, ⟨14, true, (90271/500000)⟩, ⟨15, true, (122969/1000000)⟩, ⟨157, true, (1511/15625)⟩, ⟨357, true, (75029/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [32, 88, 20, 93, 65], ⟨279, true, (79133/500000)⟩⟩, ⟨.polynomial 85, [93, 14, 18, 28, 20, 4, 71], ⟨69, true, (193247/1000000)⟩⟩, ⟨.polynomial 24, [94, 13, 19, 35, 21, 27, 72], ⟨89, true, (431879/1000000)⟩⟩, ⟨.polynomial 86, [30, 12, 110, 5, 36, 39, 54], ⟨568, true, (112417/500000)⟩⟩, ⟨.polynomial 32, [9, 4, 29, 5, 37, 98, 68], ⟨47, true, (143907/1000000)⟩⟩, ⟨.polynomial 87, [117, 20, 29, 8, 35, 102, 90], ⟨126, true, (127937/1000000)⟩⟩, ⟨.polynomial 88, [61, 95, 101, 9, 34, 21, 88], ⟨146, true, (43049/250000)⟩⟩, ⟨.polynomial 89, [119, 3, 31, 114, 37, 51, 92], ⟨268, true, (110991/1000000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (110991/1000000)⟩, ⟨146, true, (43049/250000)⟩, ⟨126, true, (127937/1000000)⟩, ⟨47, true, (143907/1000000)⟩, ⟨568, true, (112417/500000)⟩, ⟨89, true, (431879/1000000)⟩, ⟨69, true, (193247/1000000)⟩, ⟨279, true, (79133/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [64, 104, 26, 50, 106, 56, 60], ⟨689, true, (48623/250000)⟩⟩, ⟨.polynomial 91, [14, 97, 34, 99, 42, 55, 73], ⟨79, true, (1213/8000)⟩⟩, ⟨.polynomial 36, [110, 98, 28, 103, 108, 56, 77], ⟨148, true, (274173/1000000)⟩⟩, ⟨.polynomial 37, [42, 99, 29, 101, 21, 57, 75], ⟨379, true, (16671/125000)⟩⟩, ⟨.polynomial 38, [39, 100, 103, 9, 121, 3, 75], ⟨67, true, (26353/200000)⟩⟩, ⟨.polynomial 40, [26, 0, 49], ⟨37, true, (10869/31250)⟩⟩, ⟨.polynomial 41, [9, 123, 15], ⟨45, true, (85441/250000)⟩⟩, ⟨.polynomial 92, [10, 5, 108], ⟨49, true, (97133/250000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (97133/250000)⟩, ⟨45, true, (85441/250000)⟩, ⟨37, true, (10869/31250)⟩, ⟨67, true, (26353/200000)⟩, ⟨379, true, (16671/125000)⟩, ⟨148, true, (274173/1000000)⟩, ⟨79, true, (1213/8000)⟩, ⟨689, true, (48623/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [125, 3, 107], ⟨56, true, (63553/200000)⟩⟩, ⟨.polynomial 93, [99, 124, 13], ⟨56, false, (555499/1000000)⟩⟩, ⟨.polynomial 44, [21, 125, 107], ⟨18, true, (62921/200000)⟩⟩, ⟨.polynomial 94, [126, 17, 10], ⟨89, true, (480739/1000000)⟩⟩, ⟨.polynomial 95, [124, 12, 16], ⟨258, true, (17153/40000)⟩⟩, ⟨.polynomial 47, [124, 20, 111], ⟨259, true, (172133/500000)⟩⟩, ⟨.polynomial 49, [24, 10, 112], ⟨359, true, (38391/100000)⟩⟩, ⟨.polynomial 96, [24, 117, 29], ⟨145, true, (294561/1000000)⟩⟩]
def state18 : List Endpoint := [⟨145, true, (294561/1000000)⟩, ⟨359, true, (38391/100000)⟩, ⟨259, true, (172133/500000)⟩, ⟨258, true, (17153/40000)⟩, ⟨89, true, (480739/1000000)⟩, ⟨18, true, (62921/200000)⟩, ⟨56, false, (555499/1000000)⟩, ⟨56, true, (63553/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨145, true, (294561/1000000)⟩, ⟨359, true, (38391/100000)⟩, ⟨259, true, (172133/500000)⟩, ⟨258, true, (17153/40000)⟩, ⟨89, true, (480739/1000000)⟩, ⟨18, true, (62921/200000)⟩, ⟨56, false, (555499/1000000)⟩, ⟨56, true, (63553/200000)⟩, ⟨49, true, (97133/250000)⟩, ⟨45, true, (85441/250000)⟩, ⟨37, true, (10869/31250)⟩, ⟨67, true, (26353/200000)⟩, ⟨148, true, (274173/1000000)⟩, ⟨689, true, (48623/250000)⟩, ⟨268, true, (110991/1000000)⟩, ⟨146, true, (43049/250000)⟩, ⟨126, true, (127937/1000000)⟩, ⟨47, true, (143907/1000000)⟩, ⟨69, true, (193247/1000000)⟩, ⟨279, true, (79133/500000)⟩, ⟨478, true, (19831/125000)⟩, ⟨457, true, (104857/1000000)⟩, ⟨357, true, (78771/500000)⟩, ⟨16, true, (25721/200000)⟩, ⟨14, true, (90271/500000)⟩, ⟨15, true, (122969/1000000)⟩, ⟨157, true, (1511/15625)⟩, ⟨356, true, (81783/500000)⟩, ⟨378, true, (147921/1000000)⟩, ⟨358, true, (36597/250000)⟩, ⟨38, true, (52519/500000)⟩, ⟨36, true, (55671/500000)⟩, ⟨569, true, (57723/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (174609/500000)⟩, ⟨138, true, (149999/500000)⟩, ⟨247, true, (155681/500000)⟩, ⟨237, true, (63769/200000)⟩, ⟨48, true, (169371/500000)⟩, ⟨25, true, (4481/12500)⟩, ⟨135, true, (704551/1000000)⟩, ⟨249, true, (140493/200000)⟩, ⟨58, true, (724479/1000000)⟩, ⟨167, true, (134819/1000000)⟩, ⟨367, true, (104701/1000000)⟩, ⟨137, true, (17111/50000)⟩, ⟨17, true, (26591/200000)⟩, ⟨78, true, (179207/500000)⟩, ⟨27, true, (539/3125)⟩, ⟨679, false, (46923/200000)⟩, ⟨368, false, (19277/62500)⟩, ⟨278, false, (658203/1000000)⟩, ⟨37, false, (305783/500000)⟩, ⟨678, false, (273483/1000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨18, false, (697099/1000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨25, false, (332977710401/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 38, 40, 41, 42, 46, 47, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 69, 74, 75, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [20, 85, 80], ⟨489, true, (43081/125000)⟩⟩, ⟨.polynomial 97, [27, 84, 44], ⟨156, true, (324523/1000000)⟩⟩, ⟨.polynomial 98, [55, 51, 82], ⟨689, false, (207549/500000)⟩⟩, ⟨.polynomial 56, [35, 9], ⟨59, true, (65947/500000)⟩⟩, ⟨.polynomial 99, [57, 54], ⟨378, false, (48941/125000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (705439/1000000)⟩⟩, ⟨.polynomial 100, [46], ⟨345, false, (295449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [86, 102, 108, 55, 49, 10], ⟨578, true, (161057/1000000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (161057/1000000)⟩, ⟨345, false, (295449/1000000)⟩, ⟨134, false, (705439/1000000)⟩, ⟨378, false, (48941/125000)⟩, ⟨59, true, (65947/500000)⟩, ⟨689, false, (207549/500000)⟩, ⟨156, true, (324523/1000000)⟩, ⟨489, true, (43081/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 35, 15, 39, 108, 42, 92], ⟨169, true, (186951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [86, 31, 110, 19, 39, 83], ⟨78, false, (60957/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 32, 111, 20, 35, 50], ⟨157, true, (19593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [63, 55, 22, 42, 53, 40, 3], ⟨568, true, (62007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [88, 100, 30, 43, 59, 40, 92], ⟨678, true, (137181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [88, 34, 114, 30, 113, 46, 97], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [20, 97, 25, 115, 56, 2], ⟨578, true, (81407/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [89, 3, 114, 22, 89], ⟨56, false, (106461/200000)⟩⟩]
def state20 : List Endpoint := [⟨56, false, (106461/200000)⟩, ⟨578, true, (81407/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨678, true, (137181/1000000)⟩, ⟨568, true, (62007/250000)⟩, ⟨157, true, (19593/200000)⟩, ⟨78, false, (60957/100000)⟩, ⟨169, true, (186951/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [89, 97, 115, 39, 25, 16, 103], ⟨456, true, (153077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 4, 116, 28, 121, 54, 115], ⟨236, true, (3983/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [87, 1, 114, 115, 59, 20], ⟨269, true, (141081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 34, 35, 116, 117, 109, 54], ⟨368, true, (116369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [85, 101, 34, 36, 56, 106, 40], ⟨467, true, (130479/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [86, 102, 35, 37, 62, 54, 20], ⟨469, true, (359221/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [87, 103, 36, 38, 41, 8, 102], ⟨679, true, (105047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [74, 10, 37, 117, 126, 69, 28], ⟨16, true, (16381/125000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (16381/125000)⟩, ⟨679, true, (105047/1000000)⟩, ⟨469, true, (359221/1000000)⟩, ⟨467, true, (130479/1000000)⟩, ⟨368, true, (116369/1000000)⟩, ⟨269, true, (141081/1000000)⟩, ⟨236, true, (3983/31250)⟩, ⟨456, true, (153077/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (16381/125000)⟩, ⟨679, true, (105047/1000000)⟩, ⟨469, true, (359221/1000000)⟩, ⟨467, true, (130479/1000000)⟩, ⟨368, true, (116369/1000000)⟩, ⟨269, true, (141081/1000000)⟩, ⟨236, true, (3983/31250)⟩, ⟨456, true, (153077/1000000)⟩, ⟨56, false, (106461/200000)⟩, ⟨578, true, (81407/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨678, true, (137181/1000000)⟩, ⟨568, true, (62007/250000)⟩, ⟨157, true, (19593/200000)⟩, ⟨78, false, (60957/100000)⟩, ⟨169, true, (186951/1000000)⟩, ⟨345, false, (295449/1000000)⟩, ⟨134, false, (705439/1000000)⟩, ⟨378, false, (48941/125000)⟩, ⟨59, true, (65947/500000)⟩, ⟨689, false, (207549/500000)⟩, ⟨156, true, (324523/1000000)⟩, ⟨489, true, (43081/125000)⟩, ⟨359, true, (38391/100000)⟩, ⟨89, true, (480739/1000000)⟩, ⟨18, true, (62921/200000)⟩, ⟨56, true, (63553/200000)⟩, ⟨49, true, (97133/250000)⟩, ⟨45, true, (85441/250000)⟩, ⟨148, true, (274173/1000000)⟩, ⟨689, true, (48623/250000)⟩, ⟨268, true, (110991/1000000)⟩, ⟨47, true, (143907/1000000)⟩, ⟨478, true, (19831/125000)⟩, ⟨457, true, (104857/1000000)⟩, ⟨357, true, (78771/500000)⟩, ⟨14, true, (90271/500000)⟩, ⟨356, true, (81783/500000)⟩, ⟨358, true, (36597/250000)⟩, ⟨139, true, (174609/500000)⟩, ⟨138, true, (149999/500000)⟩, ⟨48, true, (169371/500000)⟩, ⟨25, true, (4481/12500)⟩, ⟨135, true, (704551/1000000)⟩, ⟨58, true, (724479/1000000)⟩, ⟨167, true, (134819/1000000)⟩, ⟨367, true, (104701/1000000)⟩, ⟨137, true, (17111/50000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨139, false, (1564249607/2500000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨345, true, (13341/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 32, 33, 36, 37, 38, 41, 44, 45, 46, 48, 51, 53, 58, 59, 62, 63, 64, 66, 67, 68, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [56, 21, 79, 37, 16, 52], ⟨456, false, (395877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 14, 48, 36, 95, 43, 94], ⟨27, true, (197839/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [57, 47, 48, 81, 45, 37], ⟨356, true, (41523/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 18, 81, 82, 83, 32, 25], ⟨468, true, (157331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 17, 80, 38, 96, 30, 4], ⟨67, true, (138223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 18, 81, 39, 46, 49, 30], ⟨78, true, (388151/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [57, 76, 81, 39, 42, 31, 96], ⟨17, true, (27663/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 77, 79, 16, 50, 47, 46], ⟨137, true, (368487/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (368487/1000000)⟩, ⟨17, true, (27663/200000)⟩, ⟨78, true, (388151/1000000)⟩, ⟨67, true, (138223/1000000)⟩, ⟨468, true, (157331/1000000)⟩, ⟨356, true, (41523/250000)⟩, ⟨27, true, (197839/1000000)⟩, ⟨456, false, (395877/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 78, 80, 17, 5, 12, 86], ⟨367, true, (106463/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 79, 81, 18, 30, 80, 24], ⟨167, true, (148269/1000000)⟩⟩, ⟨.polynomial 59, [1, 83], ⟨35, true, (706313/1000000)⟩⟩, ⟨.polynomial 0, [84, 22], ⟨58, true, (737031/1000000)⟩⟩, ⟨.polynomial 60, [96, 13], ⟨249, true, (704897/1000000)⟩⟩, ⟨.polynomial 61, [4, 86], ⟨135, true, (706313/1000000)⟩⟩, ⟨.polynomial 1, [12, 105, 99], ⟨25, true, (383839/1000000)⟩⟩, ⟨.polynomial 63, [107, 104, 11], ⟨48, true, (343331/1000000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (343331/1000000)⟩, ⟨25, true, (383839/1000000)⟩, ⟨135, true, (706313/1000000)⟩, ⟨249, true, (704897/1000000)⟩, ⟨58, true, (737031/1000000)⟩, ⟨35, true, (706313/1000000)⟩, ⟨167, true, (148269/1000000)⟩, ⟨367, true, (106463/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [107, 11, 89], ⟨56, true, (324223/1000000)⟩⟩, ⟨.polynomial 65, [83, 0, 106], ⟨568, false, (45611/100000)⟩⟩, ⟨.polynomial 66, [18, 107, 89], ⟨18, true, (39631/125000)⟩⟩, ⟨.polynomial 67, [25, 105, 16], ⟨235, true, (96637/250000)⟩⟩, ⟨.polynomial 68, [26, 104, 11], ⟨237, true, (326919/1000000)⟩⟩, ⟨.polynomial 101, [108, 107, 28], ⟨245, true, (339077/1000000)⟩⟩, ⟨.polynomial 69, [109, 106, 25], ⟨247, true, (316479/1000000)⟩⟩, ⟨.polynomial 70, [107, 54, 34], ⟨278, true, (85293/250000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (85293/250000)⟩, ⟨247, true, (316479/1000000)⟩, ⟨245, true, (339077/1000000)⟩, ⟨237, true, (326919/1000000)⟩, ⟨235, true, (96637/250000)⟩, ⟨18, true, (39631/125000)⟩, ⟨568, false, (45611/100000)⟩, ⟨56, true, (324223/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [55, 29, 54], ⟨289, true, (111641/250000)⟩⟩, ⟨.polynomial 73, [104, 29, 96], ⟨138, true, (302369/1000000)⟩⟩, ⟨.polynomial 74, [105, 104, 41], ⟨139, true, (372951/1000000)⟩⟩, ⟨.polynomial 75, [103, 102, 37], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 76, [41, 101, 18], ⟨156, true, (169617/500000)⟩⟩, ⟨.polynomial 77, [102, 101, 30], ⟨569, true, (291047/1000000)⟩⟩, ⟨.polynomial 102, [39, 102, 100], ⟨589, true, (174407/500000)⟩⟩, ⟨.polynomial 7, [19, 121, 50, 12, 95], ⟨15, true, (126367/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (126367/1000000)⟩, ⟨589, true, (174407/500000)⟩, ⟨569, true, (291047/1000000)⟩, ⟨156, true, (169617/500000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (372951/1000000)⟩, ⟨138, true, (302369/1000000)⟩, ⟨289, true, (111641/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [126, 70, 21, 120, 95], ⟨38, true, (338/3125)⟩⟩, ⟨.polynomial 103, [12, 113, 121, 114, 51], ⟨234, true, (68449/500000)⟩⟩, ⟨.polynomial 11, [117, 8, 114, 20, 51], ⟨358, true, (75149/500000)⟩⟩, ⟨.polynomial 12, [116, 9, 115, 27, 52], ⟨378, true, (31097/200000)⟩⟩, ⟨.polynomial 78, [22, 27, 71, 115, 91], ⟨356, true, (21097/125000)⟩⟩, ⟨.polynomial 104, [3, 114, 15, 117, 53], ⟨248, true, (5993/40000)⟩⟩, ⟨.polynomial 105, [27, 115, 66, 3, 104], ⟨345, true, (13403/100000)⟩⟩, ⟨.polynomial 80, [7, 74, 130, 25, 107], ⟨157, true, (24693/250000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (24693/250000)⟩, ⟨345, true, (13403/100000)⟩, ⟨248, true, (5993/40000)⟩, ⟨356, true, (21097/125000)⟩, ⟨378, true, (31097/200000)⟩, ⟨358, true, (75149/500000)⟩, ⟨234, true, (68449/500000)⟩, ⟨38, true, (338/3125)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨157, true, (24693/250000)⟩, ⟨345, true, (13403/100000)⟩, ⟨248, true, (5993/40000)⟩, ⟨356, true, (21097/125000)⟩, ⟨378, true, (31097/200000)⟩, ⟨358, true, (75149/500000)⟩, ⟨38, true, (338/3125)⟩, ⟨15, true, (126367/1000000)⟩, ⟨589, true, (174407/500000)⟩, ⟨569, true, (291047/1000000)⟩, ⟨156, true, (169617/500000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (372951/1000000)⟩, ⟨138, true, (302369/1000000)⟩, ⟨289, true, (111641/250000)⟩, ⟨278, true, (85293/250000)⟩, ⟨247, true, (316479/1000000)⟩, ⟨245, true, (339077/1000000)⟩, ⟨237, true, (326919/1000000)⟩, ⟨235, true, (96637/250000)⟩, ⟨18, true, (39631/125000)⟩, ⟨568, false, (45611/100000)⟩, ⟨56, true, (324223/1000000)⟩, ⟨48, true, (343331/1000000)⟩, ⟨25, true, (383839/1000000)⟩, ⟨135, true, (706313/1000000)⟩, ⟨249, true, (704897/1000000)⟩, ⟨58, true, (737031/1000000)⟩, ⟨167, true, (148269/1000000)⟩, ⟨367, true, (106463/1000000)⟩, ⟨137, true, (368487/1000000)⟩, ⟨17, true, (27663/200000)⟩, ⟨78, true, (388151/1000000)⟩, ⟨468, true, (157331/1000000)⟩, ⟨27, true, (197839/1000000)⟩, ⟨456, false, (395877/1000000)⟩, ⟨469, true, (359221/1000000)⟩, ⟨368, true, (116369/1000000)⟩, ⟨56, false, (106461/200000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (62007/250000)⟩, ⟨78, false, (60957/100000)⟩, ⟨169, true, (186951/1000000)⟩, ⟨134, false, (705439/1000000)⟩, ⟨689, false, (207549/500000)⟩, ⟨489, true, (43081/125000)⟩, ⟨359, true, (38391/100000)⟩, ⟨89, true, (480739/1000000)⟩, ⟨49, true, (97133/250000)⟩, ⟨45, true, (85441/250000)⟩, ⟨148, true, (274173/1000000)⟩, ⟨47, true, (143907/1000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨135, false, (86659/100000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 39, 42, 44, 48, 50, 52, 54, 55, 57, 60, 62, 63, 64, 67, 68, 69, 72, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 106, [22, 37, 91, 3, 21], ⟨36, true, (117133/1000000)⟩⟩, ⟨.polynomial 82, [23, 75, 92, 11, 22], ⟨16, true, (135277/1000000)⟩⟩, ⟨.polynomial 107, [91, 11, 90, 38, 37], ⟨269, true, (152761/1000000)⟩⟩, ⟨.polynomial 84, [54, 90, 96, 19, 75], ⟨457, true, (109501/1000000)⟩⟩, ⟨.polynomial 108, [38, 83, 35, 20, 67], ⟨47, true, (6097/40000)⟩⟩, ⟨.polynomial 109, [98, 20, 37, 92, 77], ⟨578, true, (173467/1000000)⟩⟩, ⟨.polynomial 110, [24, 6, 93, 36, 69], ⟨357, true, (163181/1000000)⟩⟩, ⟨.polynomial 21, [23, 80, 22, 85, 68], ⟨478, true, (2621/15625)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (2621/15625)⟩, ⟨357, true, (163181/1000000)⟩, ⟨578, true, (173467/1000000)⟩, ⟨47, true, (6097/40000)⟩, ⟨457, true, (109501/1000000)⟩, ⟨269, true, (152761/1000000)⟩, ⟨16, true, (135277/1000000)⟩, ⟨36, true, (117133/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [34, 81, 22, 86, 63], ⟨279, true, (10549/62500)⟩⟩, ⟨.polynomial 85, [86, 8, 21, 31, 55, 7, 68], ⟨69, true, (106017/500000)⟩⟩, ⟨.polynomial 111, [86, 16, 39, 37, 3, 101, 51], ⟨356, true, (170121/1000000)⟩⟩, ⟨.polynomial 87, [107, 21, 30, 9, 35, 93, 82], ⟨126, true, (137939/1000000)⟩⟩, ⟨.polynomial 88, [61, 86, 92, 10, 35, 22, 81], ⟨146, true, (184161/1000000)⟩⟩, ⟨.polynomial 89, [109, 53, 32, 104, 37, 50, 84], ⟨268, true, (29911/250000)⟩⟩, ⟨.polynomial 112, [25, 105, 106, 47, 62, 88, 58], ⟨14, true, (95589/500000)⟩⟩, ⟨.polynomial 113, [98, 12, 17, 96, 105, 51, 59], ⟨234, true, (148273/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (148273/1000000)⟩, ⟨14, true, (95589/500000)⟩, ⟨268, true, (29911/250000)⟩, ⟨146, true, (184161/1000000)⟩, ⟨126, true, (137939/1000000)⟩, ⟨356, true, (170121/1000000)⟩, ⟨69, true, (106017/500000)⟩, ⟨279, true, (10549/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 90, [66, 97, 29, 52, 99, 58, 59], ⟨689, true, (107381/500000)⟩⟩, ⟨.polynomial 91, [24, 90, 37, 92, 44, 56, 71], ⟨79, true, (19689/125000)⟩⟩, ⟨.polynomial 36, [103, 91, 31, 96, 101, 57, 75], ⟨148, true, (27599/100000)⟩⟩, ⟨.polynomial 37, [44, 92, 32, 94, 24, 58, 73], ⟨379, true, (134999/1000000)⟩⟩, ⟨.polynomial 38, [42, 93, 96, 67, 113, 3, 73], ⟨67, true, (71161/500000)⟩⟩, ⟨.polynomial 114, [38, 4, 109, 66, 110, 29, 81], ⟨456, true, (158451/1000000)⟩⟩, ⟨.polynomial 115, [93, 115, 15], ⟨37, false, (610409/1000000)⟩⟩, ⟨.polynomial 40, [22, 2, 52], ⟨37, true, (182959/500000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (182959/500000)⟩, ⟨37, false, (610409/1000000)⟩, ⟨456, true, (158451/1000000)⟩, ⟨67, true, (71161/500000)⟩, ⟨379, true, (134999/1000000)⟩, ⟨148, true, (27599/100000)⟩, ⟨79, true, (19689/125000)⟩, ⟨689, true, (107381/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [19, 117, 20], ⟨45, true, (177463/500000)⟩⟩, ⟨.polynomial 92, [20, 7, 103], ⟨49, true, (402937/1000000)⟩⟩, ⟨.polynomial 43, [119, 5, 102], ⟨56, true, (164161/500000)⟩⟩, ⟨.polynomial 93, [0, 96, 118], ⟨568, false, (452011/1000000)⟩⟩, ⟨.polynomial 44, [26, 119, 102], ⟨18, true, (321277/1000000)⟩⟩, ⟨.polynomial 94, [120, 19, 12], ⟨89, true, (129949/250000)⟩⟩, ⟨.polynomial 116, [119, 118, 8], ⟨245, true, (344451/1000000)⟩⟩, ⟨.polynomial 117, [17, 28, 14], ⟨289, true, (487167/1000000)⟩⟩]
def state30 : List Endpoint := [⟨289, true, (487167/1000000)⟩, ⟨245, true, (344451/1000000)⟩, ⟨89, true, (129949/250000)⟩, ⟨18, true, (321277/1000000)⟩, ⟨568, false, (452011/1000000)⟩, ⟨56, true, (164161/500000)⟩, ⟨49, true, (402937/1000000)⟩, ⟨45, true, (177463/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨289, true, (487167/1000000)⟩, ⟨245, true, (344451/1000000)⟩, ⟨89, true, (129949/250000)⟩, ⟨18, true, (321277/1000000)⟩, ⟨568, false, (452011/1000000)⟩, ⟨56, true, (164161/500000)⟩, ⟨49, true, (402937/1000000)⟩, ⟨45, true, (177463/500000)⟩, ⟨37, true, (182959/500000)⟩, ⟨37, false, (610409/1000000)⟩, ⟨67, true, (71161/500000)⟩, ⟨379, true, (134999/1000000)⟩, ⟨148, true, (27599/100000)⟩, ⟨234, true, (148273/1000000)⟩, ⟨14, true, (95589/500000)⟩, ⟨268, true, (29911/250000)⟩, ⟨146, true, (184161/1000000)⟩, ⟨126, true, (137939/1000000)⟩, ⟨356, true, (170121/1000000)⟩, ⟨69, true, (106017/500000)⟩, ⟨279, true, (10549/62500)⟩, ⟨478, true, (2621/15625)⟩, ⟨357, true, (163181/1000000)⟩, ⟨578, true, (173467/1000000)⟩, ⟨47, true, (6097/40000)⟩, ⟨457, true, (109501/1000000)⟩, ⟨36, true, (117133/1000000)⟩, ⟨157, true, (24693/250000)⟩, ⟨345, true, (13403/100000)⟩, ⟨378, true, (31097/200000)⟩, ⟨358, true, (75149/500000)⟩, ⟨38, true, (338/3125)⟩, ⟨15, true, (126367/1000000)⟩, ⟨569, true, (291047/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (372951/1000000)⟩, ⟨138, true, (302369/1000000)⟩, ⟨247, true, (316479/1000000)⟩, ⟨237, true, (326919/1000000)⟩, ⟨48, true, (343331/1000000)⟩, ⟨25, true, (383839/1000000)⟩, ⟨135, true, (706313/1000000)⟩, ⟨249, true, (704897/1000000)⟩, ⟨58, true, (737031/1000000)⟩, ⟨167, true, (148269/1000000)⟩, ⟨367, true, (106463/1000000)⟩, ⟨137, true, (368487/1000000)⟩, ⟨78, true, (388151/1000000)⟩, ⟨56, false, (106461/200000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 36, 37, 38, 39, 41, 43, 44, 45, 48, 50, 55, 56, 57, 58, 59, 60, 61, 62, 64, 70, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [22, 11, 71], ⟨359, true, (19559/50000)⟩⟩, ⟨.polynomial 96, [26, 76, 28], ⟨145, true, (301273/1000000)⟩⟩, ⟨.polynomial 52, [23, 76, 71], ⟨489, true, (22109/62500)⟩⟩, ⟨.polynomial 97, [30, 75, 47], ⟨156, true, (340041/1000000)⟩⟩, ⟨.polynomial 53, [27, 75, 73], ⟨589, true, (359467/1000000)⟩⟩, ⟨.polynomial 56, [38, 53], ⟨59, true, (34901/250000)⟩⟩, ⟨.polynomial 58, [4], ⟨134, false, (698727/1000000)⟩⟩, ⟨.polynomial 100, [35], ⟨135, false, (86597/100000)⟩⟩]
def state31 : List Endpoint := [⟨135, false, (86597/100000)⟩, ⟨134, false, (698727/1000000)⟩, ⟨59, true, (34901/250000)⟩, ⟨589, true, (359467/1000000)⟩, ⟨156, true, (340041/1000000)⟩, ⟨489, true, (22109/62500)⟩, ⟨145, true, (301273/1000000)⟩, ⟨359, true, (19559/50000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 100, [49], ⟨345, false, (293687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 27, 14, 35, 97, 44, 82], ⟨169, true, (24883/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [77, 32, 99, 18, 41, 75], ⟨78, false, (18861/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 33, 100, 19, 43, 52], ⟨157, true, (49797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 34, 101, 20, 100, 47, 85], ⟨179, true, (123043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 58, 23, 39, 56, 43, 36], ⟨568, true, (257077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 91, 33, 40, 53, 93, 11], ⟨468, true, (160369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [81, 92, 34, 41, 62, 44, 84], ⟨678, true, (143941/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (143941/1000000)⟩, ⟨468, true, (160369/1000000)⟩, ⟨568, true, (257077/1000000)⟩, ⟨179, true, (123043/1000000)⟩, ⟨157, true, (49797/500000)⟩, ⟨78, false, (18861/31250)⟩, ⟨169, true, (24883/125000)⟩, ⟨345, false, (293687/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 88, 26, 105, 59, 2], ⟨578, true, (86841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [82, 3, 104, 22, 82], ⟨56, false, (65407/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [83, 4, 105, 23, 81, 13], ⟨689, false, (103433/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 106, 29, 111, 57, 105], ⟨236, true, (32261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 36, 37, 105, 106, 99, 56], ⟨368, true, (29159/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 91, 36, 38, 58, 96, 42], ⟨467, true, (33399/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [80, 92, 37, 39, 64, 56, 19], ⟨469, true, (72809/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [81, 93, 38, 40, 43, 10, 92], ⟨679, true, (53447/500000)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (53447/500000)⟩, ⟨469, true, (72809/200000)⟩, ⟨467, true, (33399/250000)⟩, ⟨368, true, (29159/250000)⟩, ⟨236, true, (32261/250000)⟩, ⟨689, false, (103433/250000)⟩, ⟨56, false, (65407/125000)⟩, ⟨578, true, (86841/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 20, 102, 42, 15, 77], ⟨456, false, (78101/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 13, 71, 47, 117, 65, 116], ⟨27, true, (216757/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 14, 101, 51, 65, 69, 29], ⟨78, true, (395511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [79, 96, 101, 48, 41, 30, 115], ⟨17, true, (35213/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 97, 99, 11, 69, 64, 63], ⟨137, true, (47143/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [79, 98, 100, 12, 47, 8, 106], ⟨367, true, (53531/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [80, 99, 101, 13, 26, 100, 20], ⟨167, true, (1241/8000)⟩⟩, ⟨.polynomial 59, [1, 103], ⟨35, true, (22091/31250)⟩⟩]
def state34 : List Endpoint := [⟨35, true, (22091/31250)⟩, ⟨167, true, (1241/8000)⟩, ⟨367, true, (53531/500000)⟩, ⟨137, true, (47143/125000)⟩, ⟨17, true, (35213/250000)⟩, ⟨78, true, (395511/1000000)⟩, ⟨27, true, (216757/1000000)⟩, ⟨456, false, (78101/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨35, true, (22091/31250)⟩, ⟨167, true, (1241/8000)⟩, ⟨367, true, (53531/500000)⟩, ⟨137, true, (47143/125000)⟩, ⟨17, true, (35213/250000)⟩, ⟨78, true, (395511/1000000)⟩, ⟨27, true, (216757/1000000)⟩, ⟨456, false, (78101/200000)⟩, ⟨679, true, (53447/500000)⟩, ⟨469, true, (72809/200000)⟩, ⟨467, true, (33399/250000)⟩, ⟨368, true, (29159/250000)⟩, ⟨236, true, (32261/250000)⟩, ⟨689, false, (103433/250000)⟩, ⟨56, false, (65407/125000)⟩, ⟨578, true, (86841/500000)⟩, ⟨678, true, (143941/1000000)⟩, ⟨468, true, (160369/1000000)⟩, ⟨568, true, (257077/1000000)⟩, ⟨179, true, (123043/1000000)⟩, ⟨157, true, (49797/500000)⟩, ⟨78, false, (18861/31250)⟩, ⟨169, true, (24883/125000)⟩, ⟨345, false, (293687/1000000)⟩, ⟨135, false, (86597/100000)⟩, ⟨134, false, (698727/1000000)⟩, ⟨59, true, (34901/250000)⟩, ⟨489, true, (22109/62500)⟩, ⟨359, true, (19559/50000)⟩, ⟨289, true, (487167/1000000)⟩, ⟨245, true, (344451/1000000)⟩, ⟨89, true, (129949/250000)⟩, ⟨18, true, (321277/1000000)⟩, ⟨568, false, (452011/1000000)⟩, ⟨56, true, (164161/500000)⟩, ⟨49, true, (402937/1000000)⟩, ⟨45, true, (177463/500000)⟩, ⟨148, true, (27599/100000)⟩, ⟨234, true, (148273/1000000)⟩, ⟨268, true, (29911/250000)⟩, ⟨356, true, (170121/1000000)⟩, ⟨357, true, (163181/1000000)⟩, ⟨47, true, (6097/40000)⟩, ⟨345, true, (13403/100000)⟩, ⟨358, true, (75149/500000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨137, false, (106469346287/200000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨235, false, (36659/50000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45, 47, 50, 54, 56, 60, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 0, [68, 16], ⟨58, true, (743791/1000000)⟩⟩, ⟨.polynomial 60, [79, 9], ⟨249, true, (88343/125000)⟩⟩, ⟨.polynomial 61, [4, 70], ⟨135, true, (22091/31250)⟩⟩, ⟨.polynomial 1, [9, 88, 82], ⟨25, true, (402757/1000000)⟩⟩, ⟨.polynomial 63, [90, 87, 21], ⟨48, true, (346369/1000000)⟩⟩, ⟨.polynomial 67, [17, 85, 45], ⟨235, true, (78433/200000)⟩⟩, ⟨.polynomial 68, [18, 84, 8], ⟨237, true, (164553/500000)⟩⟩, ⟨.polynomial 69, [88, 85, 17], ⟨247, true, (79899/250000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (79899/250000)⟩, ⟨237, true, (164553/500000)⟩, ⟨235, true, (78433/200000)⟩, ⟨48, true, (346369/1000000)⟩, ⟨25, true, (402757/1000000)⟩, ⟨135, true, (22091/31250)⟩, ⟨249, true, (88343/125000)⟩, ⟨58, true, (743791/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [86, 47, 24], ⟨278, true, (71317/200000)⟩⟩, ⟨.polynomial 73, [83, 20, 75], ⟨138, true, (75659/250000)⟩⟩, ⟨.polynomial 74, [84, 83, 32], ⟨139, true, (48133/125000)⟩⟩, ⟨.polynomial 75, [82, 81, 30], ⟨149, true, (309043/1000000)⟩⟩, ⟨.polynomial 76, [32, 80, 13], ⟨156, true, (347719/1000000)⟩⟩, ⟨.polynomial 77, [81, 80, 21], ⟨569, true, (146447/500000)⟩⟩, ⟨.polynomial 102, [29, 81, 79], ⟨589, true, (179841/500000)⟩⟩, ⟨.polynomial 7, [14, 99, 41, 47, 74], ⟨15, true, (65281/500000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (65281/500000)⟩, ⟨589, true, (179841/500000)⟩, ⟨569, true, (146447/500000)⟩, ⟨156, true, (347719/1000000)⟩, ⟨149, true, (309043/1000000)⟩, ⟨139, true, (48133/125000)⟩, ⟨138, true, (75659/250000)⟩, ⟨278, true, (71317/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [104, 60, 16, 98, 74], ⟨38, true, (27183/250000)⟩⟩, ⟨.polynomial 11, [60, 7, 92, 14, 42], ⟨358, true, (152141/1000000)⟩⟩, ⟨.polynomial 12, [94, 8, 93, 21, 43], ⟨378, true, (158227/1000000)⟩⟩, ⟨.polynomial 78, [16, 21, 60, 93, 70], ⟨356, true, (42669/250000)⟩⟩, ⟨.polynomial 104, [58, 92, 50, 95, 43], ⟨248, true, (156027/1000000)⟩⟩, ⟨.polynomial 105, [21, 93, 57, 3, 82], ⟨345, true, (34277/250000)⟩⟩, ⟨.polynomial 80, [6, 63, 107, 19, 85], ⟨157, true, (3139/31250)⟩⟩, ⟨.polynomial 106, [57, 34, 106, 3, 56], ⟨36, true, (23967/200000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (23967/200000)⟩, ⟨157, true, (3139/31250)⟩, ⟨345, true, (34277/250000)⟩, ⟨248, true, (156027/1000000)⟩, ⟨356, true, (42669/250000)⟩, ⟨378, true, (158227/1000000)⟩, ⟨358, true, (152141/1000000)⟩, ⟨38, true, (27183/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 82, [58, 90, 107, 11, 57], ⟨16, true, (139093/1000000)⟩⟩, ⟨.polynomial 107, [106, 11, 105, 34, 32], ⟨269, true, (39113/250000)⟩⟩, ⟨.polynomial 84, [68, 105, 111, 18, 90], ⟨457, true, (112269/1000000)⟩⟩, ⟨.polynomial 108, [33, 98, 31, 19, 82], ⟨47, true, (19973/125000)⟩⟩, ⟨.polynomial 109, [113, 19, 33, 107, 92], ⟨578, true, (44721/250000)⟩⟩, ⟨.polynomial 110, [22, 6, 108, 32, 84], ⟨357, true, (41759/250000)⟩⟩, ⟨.polynomial 21, [22, 95, 21, 100, 83], ⟨478, true, (172471/1000000)⟩⟩, ⟨.polynomial 22, [29, 96, 60, 101, 79], ⟨279, true, (87503/500000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (87503/500000)⟩, ⟨478, true, (172471/1000000)⟩, ⟨357, true, (41759/250000)⟩, ⟨578, true, (44721/250000)⟩, ⟨47, true, (19973/125000)⟩, ⟨457, true, (112269/1000000)⟩, ⟨269, true, (39113/250000)⟩, ⟨16, true, (139093/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 85, [101, 8, 21, 66, 60, 7, 56], ⟨69, true, (221693/1000000)⟩⟩, ⟨.polynomial 111, [101, 16, 35, 32, 3, 116, 54], ⟨356, true, (17443/100000)⟩⟩, ⟨.polynomial 87, [122, 21, 28, 9, 30, 108, 97], ⟨126, true, (143483/1000000)⟩⟩, ⟨.polynomial 88, [71, 101, 107, 10, 30, 22, 96], ⟨146, true, (95257/500000)⟩⟩, ⟨.polynomial 89, [124, 54, 30, 119, 32, 47, 99], ⟨268, true, (61941/500000)⟩⟩, ⟨.polynomial 112, [25, 120, 121, 54, 72, 103, 50], ⟨14, true, (196089/1000000)⟩⟩, ⟨.polynomial 113, [113, 12, 17, 111, 120, 47, 51], ⟨234, true, (152071/1000000)⟩⟩, ⟨.polynomial 90, [76, 112, 29, 48, 114, 61, 64], ⟨689, true, (110453/500000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (110453/500000)⟩, ⟨234, true, (152071/1000000)⟩, ⟨14, true, (196089/1000000)⟩, ⟨268, true, (61941/500000)⟩, ⟨146, true, (95257/500000)⟩, ⟨126, true, (143483/1000000)⟩, ⟨356, true, (17443/100000)⟩, ⟨69, true, (221693/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨689, true, (110453/500000)⟩, ⟨234, true, (152071/1000000)⟩, ⟨14, true, (196089/1000000)⟩, ⟨268, true, (61941/500000)⟩, ⟨146, true, (95257/500000)⟩, ⟨126, true, (143483/1000000)⟩, ⟨356, true, (17443/100000)⟩, ⟨69, true, (221693/1000000)⟩, ⟨279, true, (87503/500000)⟩, ⟨478, true, (172471/1000000)⟩, ⟨357, true, (41759/250000)⟩, ⟨578, true, (44721/250000)⟩, ⟨47, true, (19973/125000)⟩, ⟨457, true, (112269/1000000)⟩, ⟨269, true, (39113/250000)⟩, ⟨16, true, (139093/1000000)⟩, ⟨36, true, (23967/200000)⟩, ⟨157, true, (3139/31250)⟩, ⟨345, true, (34277/250000)⟩, ⟨378, true, (158227/1000000)⟩, ⟨358, true, (152141/1000000)⟩, ⟨38, true, (27183/250000)⟩, ⟨15, true, (65281/500000)⟩, ⟨589, true, (179841/500000)⟩, ⟨569, true, (146447/500000)⟩, ⟨149, true, (309043/1000000)⟩, ⟨139, true, (48133/125000)⟩, ⟨138, true, (75659/250000)⟩, ⟨247, true, (79899/250000)⟩, ⟨237, true, (164553/500000)⟩, ⟨48, true, (346369/1000000)⟩, ⟨25, true, (402757/1000000)⟩, ⟨135, true, (22091/31250)⟩, ⟨249, true, (88343/125000)⟩, ⟨58, true, (743791/1000000)⟩, ⟨167, true, (1241/8000)⟩, ⟨367, true, (53531/500000)⟩, ⟨137, true, (47143/125000)⟩, ⟨78, true, (395511/1000000)⟩, ⟨56, false, (65407/125000)⟩, ⟨179, true, (123043/1000000)⟩, ⟨489, true, (22109/62500)⟩, ⟨245, true, (344451/1000000)⟩, ⟨89, true, (129949/250000)⟩, ⟨18, true, (321277/1000000)⟩, ⟨56, true, (164161/500000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 45, 54, 59, 67, 70, 71, 72, 74, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 91, [22, 64, 44, 66, 34, 40, 48], ⟨79, true, (80437/500000)⟩⟩, ⟨.polynomial 36, [77, 65, 28, 70, 75, 41, 52], ⟨148, true, (276579/1000000)⟩⟩, ⟨.polynomial 37, [34, 66, 29, 68, 22, 42, 50], ⟨379, true, (67829/500000)⟩⟩, ⟨.polynomial 38, [48, 67, 70, 46, 87, 3, 50], ⟨67, true, (149203/1000000)⟩⟩, ⟨.polynomial 114, [46, 4, 83, 45, 84, 27, 56], ⟨456, true, (10273/62500)⟩⟩, ⟨.polynomial 115, [67, 89, 15], ⟨37, false, (303277/500000)⟩⟩, ⟨.polynomial 40, [22, 2, 42], ⟨37, true, (3761/10000)⟩⟩, ⟨.polynomial 41, [19, 91, 20], ⟨45, true, (365053/1000000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (365053/1000000)⟩, ⟨37, true, (3761/10000)⟩, ⟨37, false, (303277/500000)⟩, ⟨456, true, (10273/62500)⟩, ⟨67, true, (149203/1000000)⟩, ⟨379, true, (67829/500000)⟩, ⟨148, true, (276579/1000000)⟩, ⟨79, true, (80437/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [20, 7, 77], ⟨49, true, (206829/500000)⟩⟩, ⟨.polynomial 43, [93, 5, 76], ⟨56, true, (335203/1000000)⟩⟩, ⟨.polynomial 93, [0, 70, 92], ⟨568, false, (44513/100000)⟩⟩, ⟨.polynomial 44, [26, 93, 76], ⟨18, true, (325093/1000000)⟩⟩, ⟨.polynomial 94, [94, 19, 12], ⟨89, true, (535599/1000000)⟩⟩, ⟨.polynomial 116, [93, 92, 8], ⟨245, true, (10949/31250)⟩⟩, ⟨.polynomial 117, [17, 28, 14], ⟨289, true, (12531/25000)⟩⟩, ⟨.polynomial 49, [25, 12, 81], ⟨359, true, (197847/500000)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (197847/500000)⟩, ⟨289, true, (12531/25000)⟩, ⟨245, true, (10949/31250)⟩, ⟨89, true, (535599/1000000)⟩, ⟨18, true, (325093/1000000)⟩, ⟨568, false, (44513/100000)⟩, ⟨56, true, (335203/1000000)⟩, ⟨49, true, (206829/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 96, [29, 86, 33], ⟨145, true, (305717/1000000)⟩⟩, ⟨.polynomial 52, [26, 86, 81], ⟨489, true, (358471/1000000)⟩⟩, ⟨.polynomial 97, [35, 85, 53], ⟨156, true, (348573/1000000)⟩⟩, ⟨.polynomial 53, [30, 85, 83], ⟨589, true, (91221/250000)⟩⟩, ⟨.polynomial 56, [44, 59], ⟨59, true, (143081/1000000)⟩⟩, ⟨.polynomial 58, [4], ⟨134, false, (694283/1000000)⟩⟩, ⟨.polynomial 100, [40], ⟨135, false, (215723/250000)⟩⟩, ⟨.polynomial 100, [55], ⟨345, false, (9159/31250)⟩⟩]
def state42 : List Endpoint := [⟨345, false, (9159/31250)⟩, ⟨135, false, (215723/250000)⟩, ⟨134, false, (694283/1000000)⟩, ⟨59, true, (143081/1000000)⟩, ⟨589, true, (91221/250000)⟩, ⟨156, true, (348573/1000000)⟩, ⟨489, true, (358471/1000000)⟩, ⟨145, true, (305717/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 30, 14, 40, 107, 50, 92], ⟨169, true, (51493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [87, 35, 109, 18, 46, 85], ⟨78, false, (119921/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 36, 110, 19, 48, 58], ⟨157, true, (101029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 37, 111, 20, 110, 53, 95], ⟨179, true, (124343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 64, 24, 44, 62, 48, 39], ⟨568, true, (52371/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [90, 101, 36, 45, 59, 103, 11], ⟨468, true, (81157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [91, 102, 37, 46, 68, 49, 94], ⟨678, true, (29263/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [70, 98, 27, 115, 19, 79, 96], ⟨178, false, (46071/100000)⟩⟩]
def state43 : List Endpoint := [⟨178, false, (46071/100000)⟩, ⟨678, true, (29263/200000)⟩, ⟨468, true, (81157/500000)⟩, ⟨568, true, (52371/200000)⟩, ⟨179, true, (124343/1000000)⟩, ⟨157, true, (101029/1000000)⟩, ⟨78, false, (119921/200000)⟩, ⟨169, true, (51493/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [92, 3, 114, 22, 92], ⟨56, false, (259239/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [93, 4, 115, 23, 91, 13], ⟨689, false, (16251/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 116, 30, 121, 63, 115], ⟨236, true, (6481/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [92, 39, 40, 115, 116, 109, 62], ⟨368, true, (116667/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [90, 101, 39, 41, 64, 106, 45], ⟨467, true, (135401/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [91, 102, 40, 42, 70, 62, 19], ⟨469, true, (5728/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [92, 103, 41, 43, 46, 10, 102], ⟨679, true, (54013/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 20, 112, 45, 15, 89], ⟨456, false, (193577/500000)⟩⟩]
def state44 : List Endpoint := [⟨456, false, (193577/500000)⟩, ⟨679, true, (54013/500000)⟩, ⟨469, true, (5728/15625)⟩, ⟨467, true, (135401/1000000)⟩, ⟨368, true, (116667/1000000)⟩, ⟨236, true, (6481/50000)⟩, ⟨689, false, (16251/40000)⟩, ⟨56, false, (259239/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, false, (193577/500000)⟩, ⟨679, true, (54013/500000)⟩, ⟨469, true, (5728/15625)⟩, ⟨467, true, (135401/1000000)⟩, ⟨368, true, (116667/1000000)⟩, ⟨236, true, (6481/50000)⟩, ⟨689, false, (16251/40000)⟩, ⟨56, false, (259239/500000)⟩, ⟨178, false, (46071/100000)⟩, ⟨678, true, (29263/200000)⟩, ⟨468, true, (81157/500000)⟩, ⟨568, true, (52371/200000)⟩, ⟨179, true, (124343/1000000)⟩, ⟨157, true, (101029/1000000)⟩, ⟨78, false, (119921/200000)⟩, ⟨169, true, (51493/250000)⟩, ⟨345, false, (9159/31250)⟩, ⟨135, false, (215723/250000)⟩, ⟨134, false, (694283/1000000)⟩, ⟨59, true, (143081/1000000)⟩, ⟨589, true, (91221/250000)⟩, ⟨156, true, (348573/1000000)⟩, ⟨489, true, (358471/1000000)⟩, ⟨359, true, (197847/500000)⟩, ⟨289, true, (12531/25000)⟩, ⟨245, true, (10949/31250)⟩, ⟨89, true, (535599/1000000)⟩, ⟨18, true, (325093/1000000)⟩, ⟨568, false, (44513/100000)⟩, ⟨56, true, (335203/1000000)⟩, ⟨49, true, (206829/500000)⟩, ⟨45, true, (365053/1000000)⟩, ⟨148, true, (276579/1000000)⟩, ⟨234, true, (152071/1000000)⟩, ⟨14, true, (196089/1000000)⟩, ⟨268, true, (61941/500000)⟩, ⟨356, true, (17443/100000)⟩, ⟨478, true, (172471/1000000)⟩, ⟨357, true, (41759/250000)⟩, ⟨578, true, (44721/250000)⟩, ⟨47, true, (19973/125000)⟩, ⟨457, true, (112269/1000000)⟩, ⟨345, true, (34277/250000)⟩, ⟨38, true, (27183/250000)⟩, ⟨139, true, (48133/125000)⟩, ⟨138, true, (75659/250000)⟩, ⟨48, true, (346369/1000000)⟩, ⟨25, true, (402757/1000000)⟩, ⟨135, true, (22091/31250)⟩, ⟨58, true, (743791/1000000)⟩, ⟨137, true, (47143/125000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨145, false, (55043628753/100000000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 41, 42, 43, 46, 49, 50, 51, 52, 53, 58, 61, 66, 67, 70, 71, 72, 74, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 13, 50, 38, 92, 47, 91], ⟨27, true, (45677/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 14, 76, 42, 47, 50, 28], ⟨78, true, (399739/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [56, 71, 76, 39, 36, 29, 90], ⟨17, true, (142131/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 72, 74, 42, 51, 48, 47], ⟨137, true, (381189/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 73, 75, 43, 40, 8, 81], ⟨367, true, (26917/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 74, 76, 44, 26, 75, 20], ⟨167, true, (79499/500000)⟩⟩, ⟨.polynomial 59, [1, 78], ⟨35, true, (353759/500000)⟩⟩, ⟨.polynomial 0, [79, 16], ⟨58, true, (149233/200000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (149233/200000)⟩, ⟨35, true, (353759/500000)⟩, ⟨167, true, (79499/500000)⟩, ⟨367, true, (26917/250000)⟩, ⟨137, true, (381189/1000000)⟩, ⟨17, true, (142131/1000000)⟩, ⟨78, true, (399739/1000000)⟩, ⟨27, true, (45677/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [90, 9], ⟨249, true, (176969/250000)⟩⟩, ⟨.polynomial 61, [4, 81], ⟨135, true, (353759/500000)⟩⟩, ⟨.polynomial 1, [9, 99, 93], ⟨25, true, (82877/200000)⟩⟩, ⟨.polynomial 63, [101, 98, 21], ⟨48, true, (174157/500000)⟩⟩, ⟨.polynomial 67, [17, 96, 48], ⟨235, true, (7941/20000)⟩⟩, ⟨.polynomial 68, [18, 95, 8], ⟨237, true, (20643/62500)⟩⟩, ⟨.polynomial 69, [99, 96, 17], ⟨247, true, (321401/1000000)⟩⟩, ⟨.polynomial 70, [97, 50, 24], ⟨278, true, (363197/1000000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (363197/1000000)⟩, ⟨247, true, (321401/1000000)⟩, ⟨237, true, (20643/62500)⟩, ⟨235, true, (7941/20000)⟩, ⟨48, true, (174157/500000)⟩, ⟨25, true, (82877/200000)⟩, ⟨135, true, (353759/500000)⟩, ⟨249, true, (176969/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 73, [94, 20, 86], ⟨138, true, (302667/1000000)⟩⟩, ⟨.polynomial 74, [95, 94, 32], ⟨139, true, (97993/250000)⟩⟩, ⟨.polynomial 75, [93, 92, 30], ⟨149, true, (310343/1000000)⟩⟩, ⟨.polynomial 76, [32, 91, 13], ⟨156, true, (353027/1000000)⟩⟩, ⟨.polynomial 77, [92, 91, 21], ⟨569, true, (147013/500000)⟩⟩, ⟨.polynomial 5, [113, 13, 10, 64, 88], ⟨28, true, (132069/1000000)⟩⟩, ⟨.polynomial 7, [14, 110, 41, 49, 85], ⟨15, true, (132719/1000000)⟩⟩, ⟨.polynomial 11, [65, 6, 102, 13, 41], ⟨358, true, (154543/1000000)⟩⟩]
def state47 : List Endpoint := [⟨358, true, (154543/1000000)⟩, ⟨15, true, (132719/1000000)⟩, ⟨28, true, (132069/1000000)⟩, ⟨569, true, (147013/500000)⟩, ⟨156, true, (353027/1000000)⟩, ⟨149, true, (310343/1000000)⟩, ⟨139, true, (97993/250000)⟩, ⟨138, true, (302667/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 12, [104, 7, 103, 20, 42], ⟨378, true, (9987/62500)⟩⟩, ⟨.polynomial 104, [58, 101, 50, 104, 41], ⟨248, true, (159429/1000000)⟩⟩, ⟨.polynomial 105, [19, 102, 57, 2, 91], ⟨345, true, (139941/1000000)⟩⟩, ⟨.polynomial 80, [4, 65, 116, 17, 94], ⟨157, true, (10151/100000)⟩⟩, ⟨.polynomial 106, [57, 32, 115, 64, 56], ⟨36, true, (62149/500000)⟩⟩, ⟨.polynomial 82, [58, 99, 116, 9, 57], ⟨16, true, (14379/100000)⟩⟩, ⟨.polynomial 107, [115, 9, 114, 32, 30], ⟨269, true, (15869/100000)⟩⟩, ⟨.polynomial 84, [71, 114, 120, 16, 99], ⟨457, true, (7153/62500)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (7153/62500)⟩, ⟨269, true, (15869/100000)⟩, ⟨16, true, (14379/100000)⟩, ⟨36, true, (62149/500000)⟩, ⟨157, true, (10151/100000)⟩, ⟨345, true, (139941/1000000)⟩, ⟨248, true, (159429/1000000)⟩, ⟨378, true, (9987/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 108, [31, 107, 29, 17, 92], ⟨47, true, (82033/500000)⟩⟩, ⟨.polynomial 109, [122, 17, 31, 116, 101], ⟨578, true, (90731/500000)⟩⟩, ⟨.polynomial 110, [20, 6, 117, 30, 94], ⟨357, true, (16911/100000)⟩⟩, ⟨.polynomial 21, [20, 104, 19, 109, 93], ⟨478, true, (174617/1000000)⟩⟩, ⟨.polynomial 118, [14, 12, 28, 122, 97], ⟨38, true, (54831/500000)⟩⟩, ⟨.polynomial 22, [28, 106, 61, 111, 91], ⟨279, true, (35447/200000)⟩⟩, ⟨.polynomial 85, [111, 9, 20, 67, 61, 8, 55], ⟨69, true, (231601/1000000)⟩⟩, ⟨.polynomial 111, [111, 2, 34, 31, 4, 126, 53], ⟨356, true, (177223/1000000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (177223/1000000)⟩, ⟨69, true, (231601/1000000)⟩, ⟨279, true, (35447/200000)⟩, ⟨38, true, (54831/500000)⟩, ⟨478, true, (174617/1000000)⟩, ⟨357, true, (16911/100000)⟩, ⟨578, true, (90731/500000)⟩, ⟨47, true, (82033/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨356, true, (177223/1000000)⟩, ⟨69, true, (231601/1000000)⟩, ⟨279, true, (35447/200000)⟩, ⟨38, true, (54831/500000)⟩, ⟨478, true, (174617/1000000)⟩, ⟨357, true, (16911/100000)⟩, ⟨578, true, (90731/500000)⟩, ⟨47, true, (82033/500000)⟩, ⟨457, true, (7153/62500)⟩, ⟨269, true, (15869/100000)⟩, ⟨16, true, (14379/100000)⟩, ⟨36, true, (62149/500000)⟩, ⟨157, true, (10151/100000)⟩, ⟨345, true, (139941/1000000)⟩, ⟨248, true, (159429/1000000)⟩, ⟨378, true, (9987/62500)⟩, ⟨358, true, (154543/1000000)⟩, ⟨15, true, (132719/1000000)⟩, ⟨569, true, (147013/500000)⟩, ⟨156, true, (353027/1000000)⟩, ⟨149, true, (310343/1000000)⟩, ⟨139, true, (97993/250000)⟩, ⟨138, true, (302667/1000000)⟩, ⟨247, true, (321401/1000000)⟩, ⟨237, true, (20643/62500)⟩, ⟨235, true, (7941/20000)⟩, ⟨48, true, (174157/500000)⟩, ⟨25, true, (82877/200000)⟩, ⟨135, true, (353759/500000)⟩, ⟨249, true, (176969/250000)⟩, ⟨58, true, (149233/200000)⟩, ⟨167, true, (79499/500000)⟩, ⟨367, true, (26917/250000)⟩, ⟨137, true, (381189/1000000)⟩, ⟨78, true, (399739/1000000)⟩, ⟨469, true, (5728/15625)⟩, ⟨368, true, (116667/1000000)⟩, ⟨236, true, (6481/50000)⟩, ⟨689, false, (16251/40000)⟩, ⟨56, false, (259239/500000)⟩, ⟨178, false, (46071/100000)⟩, ⟨468, true, (81157/500000)⟩, ⟨568, true, (52371/200000)⟩, ⟨179, true, (124343/1000000)⟩, ⟨169, true, (51493/250000)⟩, ⟨134, false, (694283/1000000)⟩, ⟨589, true, (91221/250000)⟩, ⟨489, true, (358471/1000000)⟩, ⟨245, true, (10949/31250)⟩, ⟨89, true, (535599/1000000)⟩, ⟨56, true, (335203/1000000)⟩, ⟨49, true, (206829/500000)⟩, ⟨45, true, (365053/1000000)⟩, ⟨148, true, (276579/1000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨134, true, (44956371247/100000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 42, 44, 45, 46, 47, 48, 50, 51, 52, 55, 58, 60, 62, 65, 66, 69, 70, 71, 72, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 119, [14, 79, 47, 37, 29, 36, 59], ⟨346, true, (166027/1000000)⟩⟩, ⟨.polynomial 87, [95, 20, 26, 11, 28, 81, 70], ⟨126, true, (148237/1000000)⟩⟩, ⟨.polynomial 88, [54, 74, 80, 12, 28, 21, 69], ⟨146, true, (24373/125000)⟩⟩, ⟨.polynomial 89, [97, 45, 28, 92, 30, 39, 72], ⟨268, true, (126499/1000000)⟩⟩, ⟨.polynomial 112, [24, 93, 94, 45, 55, 76, 42], ⟨14, true, (40577/200000)⟩⟩, ⟨.polynomial 113, [86, 14, 19, 84, 93, 40, 43], ⟨234, true, (2449/15625)⟩⟩, ⟨.polynomial 90, [59, 85, 28, 41, 87, 50, 51], ⟨689, true, (224451/1000000)⟩⟩, ⟨.polynomial 36, [90, 78, 29, 83, 88, 50, 65], ⟨148, true, (276999/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (276999/1000000)⟩, ⟨689, true, (224451/1000000)⟩, ⟨234, true, (2449/15625)⟩, ⟨14, true, (40577/200000)⟩, ⟨268, true, (126499/1000000)⟩, ⟨146, true, (24373/125000)⟩, ⟨126, true, (148237/1000000)⟩, ⟨346, true, (166027/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [36, 79, 30, 81, 24, 51, 64], ⟨379, true, (136327/1000000)⟩⟩, ⟨.polynomial 38, [59, 80, 83, 58, 100, 2, 64], ⟨67, true, (4777/31250)⟩⟩, ⟨.polynomial 114, [58, 3, 96, 57, 97, 56, 69], ⟨456, true, (1347/8000)⟩⟩, ⟨.polynomial 115, [80, 102, 16], ⟨37, false, (1889/3125)⟩⟩, ⟨.polynomial 40, [23, 2, 44], ⟨37, true, (38483/100000)⟩⟩, ⟨.polynomial 41, [20, 104, 21], ⟨45, true, (185757/500000)⟩⟩, ⟨.polynomial 43, [105, 4, 88], ⟨56, true, (21179/62500)⟩⟩, ⟨.polynomial 93, [0, 82, 104], ⟨568, false, (441469/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, false, (441469/1000000)⟩, ⟨56, true, (21179/62500)⟩, ⟨45, true, (185757/500000)⟩, ⟨37, true, (38483/100000)⟩, ⟨37, false, (1889/3125)⟩, ⟨456, true, (1347/8000)⟩, ⟨67, true, (4777/31250)⟩, ⟨379, true, (136327/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [26, 105, 88], ⟨18, true, (32979/100000)⟩⟩, ⟨.polynomial 94, [106, 18, 10], ⟨89, true, (137263/250000)⟩⟩, ⟨.polynomial 116, [105, 104, 7], ⟨245, true, (567/1600)⟩⟩, ⟨.polynomial 117, [15, 28, 12], ⟨289, true, (12741/25000)⟩⟩, ⟨.polynomial 120, [19, 100, 17], ⟨134, true, (454011/1000000)⟩⟩, ⟨.polynomial 49, [26, 12, 94], ⟨359, true, (398437/1000000)⟩⟩, ⟨.polynomial 96, [30, 99, 34], ⟨145, true, (154479/500000)⟩⟩, ⟨.polynomial 52, [27, 99, 94], ⟨489, true, (360617/1000000)⟩⟩]
def state52 : List Endpoint := [⟨489, true, (360617/1000000)⟩, ⟨145, true, (154479/500000)⟩, ⟨359, true, (398437/1000000)⟩, ⟨134, true, (454011/1000000)⟩, ⟨289, true, (12741/25000)⟩, ⟨245, true, (567/1600)⟩, ⟨89, true, (137263/250000)⟩, ⟨18, true, (32979/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 97, [36, 98, 55], ⟨156, true, (88377/250000)⟩⟩, ⟨.polynomial 53, [31, 98, 96], ⟨589, true, (183731/500000)⟩⟩, ⟨.polynomial 121, [66, 80, 97], ⟨189, false, (154389/250000)⟩⟩, ⟨.polynomial 56, [45, 66], ⟨59, true, (145007/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (345521/500000)⟩⟩, ⟨.polynomial 58, [8], ⟨145, false, (545989/1000000)⟩⟩, ⟨.polynomial 100, [43], ⟨135, false, (860059/1000000)⟩⟩, ⟨.polynomial 100, [59], ⟨345, false, (146241/500000)⟩⟩]
def state53 : List Endpoint := [⟨345, false, (146241/500000)⟩, ⟨135, false, (860059/1000000)⟩, ⟨145, false, (545989/1000000)⟩, ⟨134, false, (345521/500000)⟩, ⟨59, true, (145007/1000000)⟩, ⟨189, false, (154389/250000)⟩, ⟨589, true, (183731/500000)⟩, ⟨156, true, (88377/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨345, false, (146241/500000)⟩, ⟨135, false, (860059/1000000)⟩, ⟨145, false, (545989/1000000)⟩, ⟨134, false, (345521/500000)⟩, ⟨59, true, (145007/1000000)⟩, ⟨189, false, (154389/250000)⟩, ⟨589, true, (183731/500000)⟩, ⟨156, true, (88377/250000)⟩, ⟨489, true, (360617/1000000)⟩, ⟨359, true, (398437/1000000)⟩, ⟨134, true, (454011/1000000)⟩, ⟨289, true, (12741/25000)⟩, ⟨245, true, (567/1600)⟩, ⟨89, true, (137263/250000)⟩, ⟨18, true, (32979/100000)⟩, ⟨568, false, (441469/1000000)⟩, ⟨56, true, (21179/62500)⟩, ⟨45, true, (185757/500000)⟩, ⟨37, true, (38483/100000)⟩, ⟨37, false, (1889/3125)⟩, ⟨67, true, (4777/31250)⟩, ⟨148, true, (276999/1000000)⟩, ⟨234, true, (2449/15625)⟩, ⟨14, true, (40577/200000)⟩, ⟨268, true, (126499/1000000)⟩, ⟨146, true, (24373/125000)⟩, ⟨126, true, (148237/1000000)⟩, ⟨356, true, (177223/1000000)⟩, ⟨69, true, (231601/1000000)⟩, ⟨279, true, (35447/200000)⟩, ⟨38, true, (54831/500000)⟩, ⟨478, true, (174617/1000000)⟩, ⟨357, true, (16911/100000)⟩, ⟨578, true, (90731/500000)⟩, ⟨47, true, (82033/500000)⟩, ⟨457, true, (7153/62500)⟩, ⟨36, true, (62149/500000)⟩, ⟨345, true, (139941/1000000)⟩, ⟨378, true, (9987/62500)⟩, ⟨358, true, (154543/1000000)⟩, ⟨15, true, (132719/1000000)⟩, ⟨149, true, (310343/1000000)⟩, ⟨139, true, (97993/250000)⟩, ⟨138, true, (302667/1000000)⟩, ⟨247, true, (321401/1000000)⟩, ⟨237, true, (20643/62500)⟩, ⟨48, true, (174157/500000)⟩, ⟨25, true, (82877/200000)⟩, ⟨135, true, (353759/500000)⟩, ⟨249, true, (176969/250000)⟩, ⟨58, true, (149233/200000)⟩, ⟨367, true, (26917/250000)⟩, ⟨137, true, (381189/1000000)⟩, ⟨78, true, (399739/1000000)⟩, ⟨56, false, (259239/500000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨124, false, (411883/500000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45, 47, 48, 49, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 27, 16, 36, 90, 42, 76], ⟨169, true, (209907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [71, 33, 92, 19, 31, 69], ⟨78, false, (119483/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 34, 93, 20, 42, 50], ⟨157, true, (25457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 35, 94, 21, 93, 45, 79], ⟨179, true, (31271/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 55, 24, 40, 54, 43, 37], ⟨568, true, (16591/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 85, 33, 41, 51, 87, 13], ⟨468, true, (164357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 86, 34, 42, 59, 44, 78], ⟨678, true, (148069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [61, 82, 27, 98, 21, 64, 80], ⟨178, false, (456463/1000000)⟩⟩]
def state54 : List Endpoint := [⟨178, false, (456463/1000000)⟩, ⟨678, true, (148069/1000000)⟩, ⟨468, true, (164357/1000000)⟩, ⟨568, true, (16591/62500)⟩, ⟨179, true, (31271/250000)⟩, ⟨157, true, (25457/250000)⟩, ⟨78, false, (119483/200000)⟩, ⟨169, true, (209907/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 3, 97, 24, 76], ⟨56, false, (514877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 4, 98, 25, 75, 15], ⟨689, false, (402339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 99, 30, 104, 55, 98], ⟨236, true, (64969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 36, 37, 98, 99, 93, 54], ⟨368, true, (11667/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [74, 85, 36, 38, 56, 90, 43], ⟨467, true, (136529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [75, 86, 37, 39, 62, 54, 21], ⟨469, true, (184171/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [76, 87, 38, 40, 43, 10, 86], ⟨679, true, (108527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 22, 96, 42, 15, 17], ⟨456, false, (11961/31250)⟩⟩]
def state55 : List Endpoint := [⟨456, false, (11961/31250)⟩, ⟨679, true, (108527/1000000)⟩, ⟨469, true, (184171/500000)⟩, ⟨467, true, (136529/1000000)⟩, ⟨368, true, (11667/100000)⟩, ⟨236, true, (64969/500000)⟩, ⟨689, false, (402339/1000000)⟩, ⟨56, false, (514877/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 13, 68, 48, 110, 63, 109], ⟨27, true, (235441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 14, 95, 52, 63, 67, 31], ⟨78, true, (404167/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [76, 90, 95, 49, 41, 32, 108], ⟨17, true, (17977/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [75, 91, 93, 52, 67, 62, 61], ⟨137, true, (95873/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [76, 92, 94, 53, 47, 8, 100], ⟨367, true, (54029/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [77, 93, 95, 54, 28, 94, 20], ⟨167, true, (40299/250000)⟩⟩, ⟨.polynomial 59, [1, 97], ⟨35, true, (176977/250000)⟩⟩, ⟨.polynomial 0, [98, 16], ⟨58, true, (747919/1000000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (747919/1000000)⟩, ⟨35, true, (176977/250000)⟩, ⟨167, true, (40299/250000)⟩, ⟨367, true, (54029/500000)⟩, ⟨137, true, (95873/250000)⟩, ⟨17, true, (17977/125000)⟩, ⟨78, true, (404167/1000000)⟩, ⟨27, true, (235441/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨58, true, (747919/1000000)⟩, ⟨35, true, (176977/250000)⟩, ⟨167, true, (40299/250000)⟩, ⟨367, true, (54029/500000)⟩, ⟨137, true, (95873/250000)⟩, ⟨17, true, (17977/125000)⟩, ⟨78, true, (404167/1000000)⟩, ⟨27, true, (235441/1000000)⟩, ⟨456, false, (11961/31250)⟩, ⟨679, true, (108527/1000000)⟩, ⟨469, true, (184171/500000)⟩, ⟨467, true, (136529/1000000)⟩, ⟨368, true, (11667/100000)⟩, ⟨236, true, (64969/500000)⟩, ⟨689, false, (402339/1000000)⟩, ⟨56, false, (514877/1000000)⟩, ⟨178, false, (456463/1000000)⟩, ⟨678, true, (148069/1000000)⟩, ⟨468, true, (164357/1000000)⟩, ⟨568, true, (16591/62500)⟩, ⟨179, true, (31271/250000)⟩, ⟨157, true, (25457/250000)⟩, ⟨78, false, (119483/200000)⟩, ⟨169, true, (209907/1000000)⟩, ⟨345, false, (146241/500000)⟩, ⟨135, false, (860059/1000000)⟩, ⟨134, false, (345521/500000)⟩, ⟨59, true, (145007/1000000)⟩, ⟨189, false, (154389/250000)⟩, ⟨589, true, (183731/500000)⟩, ⟨489, true, (360617/1000000)⟩, ⟨359, true, (398437/1000000)⟩, ⟨134, true, (454011/1000000)⟩, ⟨289, true, (12741/25000)⟩, ⟨245, true, (567/1600)⟩, ⟨89, true, (137263/250000)⟩, ⟨18, true, (32979/100000)⟩, ⟨568, false, (441469/1000000)⟩, ⟨56, true, (21179/62500)⟩, ⟨45, true, (185757/500000)⟩, ⟨148, true, (276999/1000000)⟩, ⟨234, true, (2449/15625)⟩, ⟨268, true, (126499/1000000)⟩, ⟨356, true, (177223/1000000)⟩, ⟨38, true, (54831/500000)⟩, ⟨357, true, (16911/100000)⟩, ⟨47, true, (82033/500000)⟩, ⟨345, true, (139941/1000000)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨89, false, (873333/1000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 48, 51, 54, 56, 58, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [76, 9], ⟨249, true, (708377/1000000)⟩⟩, ⟨.polynomial 61, [4, 68], ⟨135, true, (176977/250000)⟩⟩, ⟨.polynomial 1, [9, 85, 79], ⟨25, true, (421441/1000000)⟩⟩, ⟨.polynomial 63, [87, 84, 21], ⟨48, true, (350357/1000000)⟩⟩, ⟨.polynomial 67, [17, 82, 47], ⟨235, true, (400161/1000000)⟩⟩, ⟨.polynomial 68, [18, 81, 8], ⟨237, true, (82749/250000)⟩⟩, ⟨.polynomial 69, [85, 82, 17], ⟨247, true, (322529/1000000)⟩⟩, ⟨.polynomial 70, [83, 49, 24], ⟨278, true, (22973/62500)⟩⟩]
def state57 : List Endpoint := [⟨278, true, (22973/62500)⟩, ⟨247, true, (322529/1000000)⟩, ⟨237, true, (82749/250000)⟩, ⟨235, true, (400161/1000000)⟩, ⟨48, true, (350357/1000000)⟩, ⟨25, true, (421441/1000000)⟩, ⟨135, true, (176977/250000)⟩, ⟨249, true, (708377/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 73, [81, 20, 73], ⟨138, true, (30267/100000)⟩⟩, ⟨.polynomial 74, [82, 81, 32], ⟨139, true, (395907/1000000)⟩⟩, ⟨.polynomial 75, [80, 79, 30], ⟨149, true, (77771/250000)⟩⟩, ⟨.polynomial 76, [32, 78, 13], ⟨156, true, (44503/125000)⟩⟩, ⟨.polynomial 77, [79, 78, 21], ⟨569, true, (294527/1000000)⟩⟩, ⟨.polynomial 5, [99, 13, 10, 57, 75], ⟨28, true, (26719/200000)⟩⟩, ⟨.polynomial 7, [14, 96, 41, 50, 72], ⟨15, true, (67201/500000)⟩⟩, ⟨.polynomial 11, [62, 6, 89, 13, 41], ⟨358, true, (78281/500000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (78281/500000)⟩, ⟨15, true, (67201/500000)⟩, ⟨28, true, (26719/200000)⟩, ⟨569, true, (294527/1000000)⟩, ⟨156, true, (44503/125000)⟩, ⟨149, true, (77771/250000)⟩, ⟨139, true, (395907/1000000)⟩, ⟨138, true, (30267/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 12, [91, 7, 90, 20, 42], ⟨378, true, (160853/1000000)⟩⟩, ⟨.polynomial 104, [58, 88, 51, 91, 41], ⟨248, true, (162517/1000000)⟩⟩, ⟨.polynomial 105, [19, 89, 57, 2, 78], ⟨345, true, (28397/200000)⟩⟩, ⟨.polynomial 80, [4, 64, 102, 17, 81], ⟨157, true, (51099/500000)⟩⟩, ⟨.polynomial 81, [56, 9, 102, 60, 48], ⟨14, true, (1299/6250)⟩⟩, ⟨.polynomial 106, [59, 33, 102, 64, 58], ⟨36, true, (126887/1000000)⟩⟩, ⟨.polynomial 82, [60, 87, 103, 10, 59], ⟨16, true, (29277/200000)⟩⟩, ⟨.polynomial 107, [102, 10, 101, 33, 31], ⟨269, true, (80531/500000)⟩⟩]
def state59 : List Endpoint := [⟨269, true, (80531/500000)⟩, ⟨16, true, (29277/200000)⟩, ⟨36, true, (126887/1000000)⟩, ⟨14, true, (1299/6250)⟩, ⟨157, true, (51099/500000)⟩, ⟨345, true, (28397/200000)⟩, ⟨248, true, (162517/1000000)⟩, ⟨378, true, (160853/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 84, [70, 101, 107, 17, 87], ⟨457, true, (23147/200000)⟩⟩, ⟨.polynomial 108, [32, 95, 30, 18, 81], ⟨47, true, (837/5000)⟩⟩, ⟨.polynomial 109, [109, 18, 32, 103, 89], ⟨578, true, (36711/200000)⟩⟩, ⟨.polynomial 110, [21, 7, 104, 31, 83], ⟨357, true, (170369/1000000)⟩⟩, ⟨.polynomial 21, [21, 92, 20, 97, 82], ⟨478, true, (8801/50000)⟩⟩, ⟨.polynomial 118, [15, 13, 29, 109, 86], ⟨38, true, (110479/1000000)⟩⟩, ⟨.polynomial 22, [29, 94, 63, 99, 81], ⟨279, true, (8927/50000)⟩⟩, ⟨.polynomial 85, [99, 9, 21, 69, 62, 8, 56], ⟨69, true, (237523/1000000)⟩⟩]
def state60 : List Endpoint := [⟨69, true, (237523/1000000)⟩, ⟨279, true, (8927/50000)⟩, ⟨38, true, (110479/1000000)⟩, ⟨478, true, (8801/50000)⟩, ⟨357, true, (170369/1000000)⟩, ⟨578, true, (36711/200000)⟩, ⟨47, true, (837/5000)⟩, ⟨457, true, (23147/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 111, [99, 2, 35, 32, 4, 113, 54], ⟨356, true, (179/1000)⟩⟩, ⟨.polynomial 119, [15, 105, 63, 46, 32, 45, 86], ⟨346, true, (83441/500000)⟩⟩, ⟨.polynomial 87, [120, 22, 29, 11, 31, 107, 96], ⟨126, true, (15103/100000)⟩⟩, ⟨.polynomial 88, [74, 100, 106, 12, 31, 23, 95], ⟨146, true, (197977/1000000)⟩⟩, ⟨.polynomial 89, [122, 55, 31, 117, 33, 48, 98], ⟨268, true, (128171/1000000)⟩⟩, ⟨.polynomial 113, [111, 13, 19, 109, 117, 47, 51], ⟨234, true, (2499/15625)⟩⟩, ⟨.polynomial 90, [78, 110, 29, 48, 112, 61, 64], ⟨689, true, (226857/1000000)⟩⟩, ⟨.polynomial 122, [24, 103, 107, 45, 121, 12, 55], ⟨59, true, (1177/8000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (1177/8000)⟩, ⟨689, true, (226857/1000000)⟩, ⟨234, true, (2499/15625)⟩, ⟨268, true, (128171/1000000)⟩, ⟨146, true, (197977/1000000)⟩, ⟨126, true, (15103/100000)⟩, ⟨346, true, (83441/500000)⟩, ⟨356, true, (179/1000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨59, true, (1177/8000)⟩, ⟨689, true, (226857/1000000)⟩, ⟨234, true, (2499/15625)⟩, ⟨268, true, (128171/1000000)⟩, ⟨146, true, (197977/1000000)⟩, ⟨126, true, (15103/100000)⟩, ⟨346, true, (83441/500000)⟩, ⟨356, true, (179/1000)⟩, ⟨69, true, (237523/1000000)⟩, ⟨279, true, (8927/50000)⟩, ⟨38, true, (110479/1000000)⟩, ⟨478, true, (8801/50000)⟩, ⟨357, true, (170369/1000000)⟩, ⟨578, true, (36711/200000)⟩, ⟨47, true, (837/5000)⟩, ⟨457, true, (23147/200000)⟩, ⟨269, true, (80531/500000)⟩, ⟨16, true, (29277/200000)⟩, ⟨36, true, (126887/1000000)⟩, ⟨14, true, (1299/6250)⟩, ⟨157, true, (51099/500000)⟩, ⟨345, true, (28397/200000)⟩, ⟨378, true, (160853/1000000)⟩, ⟨358, true, (78281/500000)⟩, ⟨15, true, (67201/500000)⟩, ⟨149, true, (77771/250000)⟩, ⟨139, true, (395907/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨247, true, (322529/1000000)⟩, ⟨237, true, (82749/250000)⟩, ⟨48, true, (350357/1000000)⟩, ⟨25, true, (421441/1000000)⟩, ⟨135, true, (176977/250000)⟩, ⟨249, true, (708377/1000000)⟩, ⟨58, true, (747919/1000000)⟩, ⟨167, true, (40299/250000)⟩, ⟨367, true, (54029/500000)⟩, ⟨137, true, (95873/250000)⟩, ⟨78, true, (404167/1000000)⟩, ⟨368, true, (11667/100000)⟩, ⟨56, false, (514877/1000000)⟩, ⟨178, false, (456463/1000000)⟩, ⟨179, true, (31271/250000)⟩, ⟨589, true, (183731/500000)⟩, ⟨489, true, (360617/1000000)⟩, ⟨134, true, (454011/1000000)⟩, ⟨245, true, (567/1600)⟩, ⟨89, true, (137263/250000)⟩, ⟨56, true, (21179/62500)⟩, ⟨179, false, (49969142307/200000000000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 46, 52, 55, 56, 60, 69, 70, 72, 74, 75, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 36, [45, 64, 27, 69, 74, 42, 53], ⟨148, true, (3483/12500)⟩⟩, ⟨.polynomial 37, [33, 65, 28, 67, 24, 43, 52], ⟨379, true, (136813/1000000)⟩⟩, ⟨.polynomial 38, [50, 66, 69, 49, 85, 3, 52], ⟨67, true, (38897/250000)⟩⟩, ⟨.polynomial 114, [49, 4, 81, 47, 82, 46, 57], ⟨456, true, (21363/125000)⟩⟩, ⟨.polynomial 115, [66, 87, 16], ⟨37, false, (603221/1000000)⟩⟩, ⟨.polynomial 40, [23, 2, 41], ⟨37, true, (390533/1000000)⟩⟩, ⟨.polynomial 41, [20, 89, 21], ⟨45, true, (75227/200000)⟩⟩, ⟨.polynomial 43, [90, 4, 74], ⟨56, true, (85397/250000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (85397/250000)⟩, ⟨45, true, (75227/200000)⟩, ⟨37, true, (390533/1000000)⟩, ⟨37, false, (603221/1000000)⟩, ⟨456, true, (21363/125000)⟩, ⟨67, true, (38897/250000)⟩, ⟨379, true, (136813/1000000)⟩, ⟨148, true, (3483/12500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 93, [0, 68, 89], ⟨568, false, (87749/200000)⟩⟩, ⟨.polynomial 123, [92, 69, 22], ⟨78, false, (298389/500000)⟩⟩, ⟨.polynomial 44, [27, 91, 75], ⟨18, true, (66477/200000)⟩⟩, ⟨.polynomial 94, [92, 19, 12], ⟨89, true, (27869/50000)⟩⟩, ⟨.polynomial 124, [2, 71, 76], ⟨89, false, (871819/1000000)⟩⟩, ⟨.polynomial 116, [92, 91, 9], ⟨245, true, (44613/125000)⟩⟩, ⟨.polynomial 117, [17, 30, 15], ⟨289, true, (51609/100000)⟩⟩, ⟨.polynomial 120, [21, 88, 19], ⟨134, true, (457859/1000000)⟩⟩]
def state63 : List Endpoint := [⟨134, true, (457859/1000000)⟩, ⟨289, true, (51609/100000)⟩, ⟨245, true, (44613/125000)⟩, ⟨89, false, (871819/1000000)⟩, ⟨89, true, (27869/50000)⟩, ⟨18, true, (66477/200000)⟩, ⟨78, false, (298389/500000)⟩, ⟨568, false, (87749/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [28, 14, 82], ⟨359, true, (200091/500000)⟩⟩, ⟨.polynomial 96, [32, 87, 37], ⟨145, true, (310933/1000000)⟩⟩, ⟨.polynomial 52, [29, 87, 82], ⟨489, true, (18101/50000)⟩⟩, ⟨.polynomial 97, [39, 86, 54], ⟨156, true, (178197/500000)⟩⟩, ⟨.polynomial 53, [33, 86, 84], ⟨589, true, (73911/200000)⟩⟩, ⟨.polynomial 121, [62, 70, 85], ⟨189, false, (613309/1000000)⟩⟩, ⟨.polynomial 58, [4], ⟨134, false, (689067/1000000)⟩⟩, ⟨.polynomial 58, [7], ⟨145, false, (542141/1000000)⟩⟩]
def state64 : List Endpoint := [⟨145, false, (542141/1000000)⟩, ⟨134, false, (689067/1000000)⟩, ⟨189, false, (613309/1000000)⟩, ⟨589, true, (73911/200000)⟩, ⟨156, true, (178197/500000)⟩, ⟨489, true, (18101/50000)⟩, ⟨145, true, (310933/1000000)⟩, ⟨359, true, (200091/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 100, [45], ⟨135, false, (171603/200000)⟩⟩, ⟨.polynomial 100, [57], ⟨345, false, (73023/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 33, 18, 44, 108, 52, 94], ⟨169, true, (106199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [89, 39, 110, 21, 37, 87], ⟨78, false, (596059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [90, 40, 111, 22, 52, 60], ⟨157, true, (102393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 41, 112, 23, 111, 55, 97], ⟨179, true, (125507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [25, 66, 27, 48, 64, 53, 43], ⟨568, true, (67043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 103, 39, 49, 61, 105, 12], ⟨468, true, (33137/200000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (33137/200000)⟩, ⟨568, true, (67043/250000)⟩, ⟨179, true, (125507/1000000)⟩, ⟨157, true, (102393/1000000)⟩, ⟨78, false, (596059/1000000)⟩, ⟨169, true, (106199/500000)⟩, ⟨345, false, (73023/250000)⟩, ⟨135, false, (171603/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 104, 40, 50, 70, 54, 96], ⟨678, true, (29879/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [73, 100, 30, 116, 22, 84, 98], ⟨178, false, (453381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [94, 3, 115, 26, 94], ⟨56, false, (512161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [95, 4, 116, 27, 22, 14], ⟨689, false, (49829/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 117, 33, 122, 65, 116], ⟨236, true, (130133/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [93, 102, 40, 42, 65, 107, 48], ⟨467, true, (3431/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [94, 103, 41, 43, 71, 63, 19], ⟨469, true, (46171/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [95, 104, 42, 44, 48, 9, 103], ⟨679, true, (54413/500000)⟩⟩]
def state66 : List Endpoint := [⟨679, true, (54413/500000)⟩, ⟨469, true, (46171/125000)⟩, ⟨467, true, (3431/25000)⟩, ⟨236, true, (130133/1000000)⟩, ⟨689, false, (49829/125000)⟩, ⟨56, false, (512161/1000000)⟩, ⟨178, false, (453381/1000000)⟩, ⟨678, true, (29879/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨679, true, (54413/500000)⟩, ⟨469, true, (46171/125000)⟩, ⟨467, true, (3431/25000)⟩, ⟨236, true, (130133/1000000)⟩, ⟨689, false, (49829/125000)⟩, ⟨56, false, (512161/1000000)⟩, ⟨178, false, (453381/1000000)⟩, ⟨678, true, (29879/200000)⟩, ⟨468, true, (33137/200000)⟩, ⟨568, true, (67043/250000)⟩, ⟨179, true, (125507/1000000)⟩, ⟨157, true, (102393/1000000)⟩, ⟨78, false, (596059/1000000)⟩, ⟨169, true, (106199/500000)⟩, ⟨345, false, (73023/250000)⟩, ⟨135, false, (171603/200000)⟩, ⟨145, false, (542141/1000000)⟩, ⟨134, false, (689067/1000000)⟩, ⟨189, false, (613309/1000000)⟩, ⟨589, true, (73911/200000)⟩, ⟨156, true, (178197/500000)⟩, ⟨489, true, (18101/50000)⟩, ⟨359, true, (200091/500000)⟩, ⟨134, true, (457859/1000000)⟩, ⟨289, true, (51609/100000)⟩, ⟨245, true, (44613/125000)⟩, ⟨89, false, (871819/1000000)⟩, ⟨89, true, (27869/50000)⟩, ⟨18, true, (66477/200000)⟩, ⟨568, false, (87749/200000)⟩, ⟨56, true, (85397/250000)⟩, ⟨45, true, (75227/200000)⟩, ⟨67, true, (38897/250000)⟩, ⟨148, true, (3483/12500)⟩, ⟨59, true, (1177/8000)⟩, ⟨234, true, (2499/15625)⟩, ⟨268, true, (128171/1000000)⟩, ⟨356, true, (179/1000)⟩, ⟨38, true, (110479/1000000)⟩, ⟨478, true, (8801/50000)⟩, ⟨357, true, (170369/1000000)⟩, ⟨578, true, (36711/200000)⟩, ⟨47, true, (837/5000)⟩, ⟨457, true, (23147/200000)⟩, ⟨36, true, (126887/1000000)⟩, ⟨14, true, (1299/6250)⟩, ⟨345, true, (28397/200000)⟩, ⟨139, true, (395907/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨48, true, (350357/1000000)⟩, ⟨25, true, (421441/1000000)⟩, ⟨135, true, (176977/250000)⟩, ⟨58, true, (747919/1000000)⟩, ⟨137, true, (95873/250000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 37, 39, 40, 42, 43, 47, 50, 51, 52, 53, 54, 55, 58, 59, 61, 66, 67, 70, 71, 72, 74, 77, 79, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 20, 78, 37, 14, 16], ⟨456, false, (94879/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 12, 54, 41, 92, 51, 91], ⟨27, true, (239797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 13, 77, 45, 51, 54, 30], ⟨78, true, (20353/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [60, 72, 77, 42, 48, 31, 90], ⟨17, true, (144923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 73, 75, 45, 55, 52, 51], ⟨137, true, (24057/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 74, 76, 46, 42, 59, 82], ⟨367, true, (54153/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 75, 77, 47, 26, 76, 19], ⟨167, true, (40663/250000)⟩⟩, ⟨.polynomial 59, [1, 79], ⟨35, true, (177039/250000)⟩⟩]
def state67 : List Endpoint := [⟨35, true, (177039/250000)⟩, ⟨167, true, (40663/250000)⟩, ⟨367, true, (54153/500000)⟩, ⟨137, true, (24057/62500)⟩, ⟨17, true, (144923/1000000)⟩, ⟨78, true, (20353/50000)⟩, ⟨27, true, (239797/1000000)⟩, ⟨456, false, (94879/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 0, [80, 15], ⟨58, true, (149849/200000)⟩⟩, ⟨.polynomial 60, [90, 9], ⟨249, true, (177169/250000)⟩⟩, ⟨.polynomial 61, [4, 82], ⟨135, true, (177039/250000)⟩⟩, ⟨.polynomial 1, [9, 99, 93], ⟨25, true, (425797/1000000)⟩⟩, ⟨.polynomial 62, [56, 44, 6], ⟨37, true, (390781/1000000)⟩⟩, ⟨.polynomial 63, [102, 99, 21], ⟨48, true, (70337/200000)⟩⟩, ⟨.polynomial 67, [17, 97, 51], ⟨235, true, (402133/1000000)⟩⟩, ⟨.polynomial 68, [18, 96, 9], ⟨237, true, (331439/1000000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (331439/1000000)⟩, ⟨235, true, (402133/1000000)⟩, ⟨48, true, (70337/200000)⟩, ⟨37, true, (390781/1000000)⟩, ⟨25, true, (425797/1000000)⟩, ⟨135, true, (177039/250000)⟩, ⟨249, true, (177169/250000)⟩, ⟨58, true, (149849/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 69, [100, 97, 18], ⟨247, true, (8081/25000)⟩⟩, ⟨.polynomial 70, [98, 53, 24], ⟨278, true, (185283/500000)⟩⟩, ⟨.polynomial 74, [96, 95, 31], ⟨139, true, (199199/500000)⟩⟩, ⟨.polynomial 75, [94, 93, 29], ⟨149, true, (311507/1000000)⟩⟩, ⟨.polynomial 76, [31, 92, 13], ⟨156, true, (71609/200000)⟩⟩, ⟨.polynomial 77, [93, 92, 21], ⟨569, true, (147413/500000)⟩⟩, ⟨.polynomial 5, [113, 13, 10, 60, 89], ⟨28, true, (13469/100000)⟩⟩, ⟨.polynomial 7, [14, 110, 57, 51, 49], ⟨15, true, (8501/62500)⟩⟩]
def state69 : List Endpoint := [⟨15, true, (8501/62500)⟩, ⟨28, true, (13469/100000)⟩, ⟨569, true, (147413/500000)⟩, ⟨156, true, (71609/200000)⟩, ⟨149, true, (311507/1000000)⟩, ⟨139, true, (199199/500000)⟩, ⟨278, true, (185283/500000)⟩, ⟨247, true, (8081/25000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 11, [70, 72, 103, 13, 41], ⟨358, true, (78971/500000)⟩⟩, ⟨.polynomial 12, [105, 73, 104, 20, 42], ⟨378, true, (80753/500000)⟩⟩, ⟨.polynomial 104, [61, 102, 51, 105, 40], ⟨248, true, (82279/500000)⟩⟩, ⟨.polynomial 105, [19, 103, 58, 2, 92], ⟨345, true, (71717/500000)⟩⟩, ⟨.polynomial 80, [4, 68, 116, 17, 95], ⟨157, true, (102737/1000000)⟩⟩, ⟨.polynomial 81, [57, 9, 116, 62, 47], ⟨14, true, (105537/500000)⟩⟩, ⟨.polynomial 106, [60, 84, 116, 67, 59], ⟨36, true, (16097/125000)⟩⟩, ⟨.polynomial 82, [61, 101, 117, 10, 60], ⟨16, true, (148299/1000000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (148299/1000000)⟩, ⟨36, true, (16097/125000)⟩, ⟨14, true, (105537/500000)⟩, ⟨157, true, (102737/1000000)⟩, ⟨345, true, (71717/500000)⟩, ⟨248, true, (82279/500000)⟩, ⟨378, true, (80753/500000)⟩, ⟨358, true, (78971/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨16, true, (148299/1000000)⟩, ⟨36, true, (16097/125000)⟩, ⟨14, true, (105537/500000)⟩, ⟨157, true, (102737/1000000)⟩, ⟨345, true, (71717/500000)⟩, ⟨248, true, (82279/500000)⟩, ⟨378, true, (80753/500000)⟩, ⟨358, true, (78971/500000)⟩, ⟨15, true, (8501/62500)⟩, ⟨28, true, (13469/100000)⟩, ⟨569, true, (147413/500000)⟩, ⟨156, true, (71609/200000)⟩, ⟨149, true, (311507/1000000)⟩, ⟨139, true, (199199/500000)⟩, ⟨278, true, (185283/500000)⟩, ⟨247, true, (8081/25000)⟩, ⟨237, true, (331439/1000000)⟩, ⟨235, true, (402133/1000000)⟩, ⟨48, true, (70337/200000)⟩, ⟨37, true, (390781/1000000)⟩, ⟨25, true, (425797/1000000)⟩, ⟨135, true, (177039/250000)⟩, ⟨249, true, (177169/250000)⟩, ⟨58, true, (149849/200000)⟩, ⟨167, true, (40663/250000)⟩, ⟨367, true, (54153/500000)⟩, ⟨137, true, (24057/62500)⟩, ⟨17, true, (144923/1000000)⟩, ⟨78, true, (20353/50000)⟩, ⟨27, true, (239797/1000000)⟩, ⟨456, false, (94879/250000)⟩, ⟨469, true, (46171/125000)⟩, ⟨236, true, (130133/1000000)⟩, ⟨689, false, (49829/125000)⟩, ⟨56, false, (512161/1000000)⟩, ⟨178, false, (453381/1000000)⟩, ⟨568, true, (67043/250000)⟩, ⟨179, true, (125507/1000000)⟩, ⟨78, false, (596059/1000000)⟩, ⟨169, true, (106199/500000)⟩, ⟨135, false, (171603/200000)⟩, ⟨134, false, (689067/1000000)⟩, ⟨589, true, (73911/200000)⟩, ⟨489, true, (18101/50000)⟩, ⟨359, true, (200091/500000)⟩, ⟨134, true, (457859/1000000)⟩, ⟨289, true, (51609/100000)⟩, ⟨245, true, (44613/125000)⟩, ⟨89, true, (27869/50000)⟩, ⟨56, true, (85397/250000)⟩, ⟨45, true, (75227/200000)⟩, ⟨148, true, (3483/12500)⟩, ⟨47, true, (837/5000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 41, 42, 44, 45, 47, 49, 51, 53, 54, 55, 56, 57, 59, 62, 63, 65, 74, 80, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 107, [84, 10, 83, 31, 30], ⟨269, true, (4069/25000)⟩⟩, ⟨.polynomial 83, [20, 83, 89, 17, 69], ⟨357, true, (85889/500000)⟩⟩, ⟨.polynomial 84, [54, 84, 90, 17, 70], ⟨457, true, (116697/1000000)⟩⟩, ⟨.polynomial 108, [32, 78, 30, 18, 65], ⟨47, true, (169521/1000000)⟩⟩, ⟨.polynomial 109, [92, 18, 32, 86, 72], ⟨578, true, (46239/250000)⟩⟩, ⟨.polynomial 21, [20, 74, 19, 79, 65], ⟨478, true, (88483/500000)⟩⟩, ⟨.polynomial 118, [15, 13, 29, 91, 69], ⟨38, true, (55533/500000)⟩⟩, ⟨.polynomial 22, [29, 76, 53, 81, 64], ⟨279, true, (179529/1000000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (179529/1000000)⟩, ⟨38, true, (55533/500000)⟩, ⟨478, true, (88483/500000)⟩, ⟨578, true, (46239/250000)⟩, ⟨47, true, (169521/1000000)⟩, ⟨457, true, (116697/1000000)⟩, ⟨357, true, (85889/500000)⟩, ⟨269, true, (4069/25000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 85, [81, 9, 21, 57, 52, 8, 48], ⟨69, true, (241733/1000000)⟩⟩, ⟨.polynomial 111, [81, 2, 34, 32, 7, 95, 47], ⟨356, true, (180271/1000000)⟩⟩, ⟨.polynomial 119, [15, 87, 53, 42, 32, 64, 69], ⟨346, true, (167433/1000000)⟩⟩, ⟨.polynomial 87, [102, 22, 28, 11, 31, 89, 78], ⟨126, true, (19117/125000)⟩⟩, ⟨.polynomial 88, [62, 82, 88, 12, 30, 23, 77], ⟨146, true, (50007/250000)⟩⟩, ⟨.polynomial 89, [104, 49, 30, 99, 33, 67, 80], ⟨268, true, (6463/50000)⟩⟩, ⟨.polynomial 113, [93, 13, 19, 91, 99, 45, 47], ⟨234, true, (32507/200000)⟩⟩, ⟨.polynomial 90, [66, 92, 68, 46, 94, 54, 56], ⟨689, true, (57129/250000)⟩⟩]
def state72 : List Endpoint := [⟨689, true, (57129/250000)⟩, ⟨234, true, (32507/200000)⟩, ⟨268, true, (6463/50000)⟩, ⟨146, true, (50007/250000)⟩, ⟨126, true, (19117/125000)⟩, ⟨346, true, (167433/1000000)⟩, ⟨356, true, (180271/1000000)⟩, ⟨69, true, (241733/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 122, [24, 85, 89, 44, 103, 11, 51], ⟨59, true, (149337/1000000)⟩⟩, ⟨.polynomial 36, [62, 86, 70, 91, 96, 54, 75], ⟨148, true, (279989/1000000)⟩⟩, ⟨.polynomial 37, [39, 87, 71, 89, 25, 55, 74], ⟨379, true, (137129/1000000)⟩⟩, ⟨.polynomial 38, [68, 88, 91, 67, 107, 3, 74], ⟨67, true, (78681/500000)⟩⟩, ⟨.polynomial 114, [67, 4, 103, 63, 104, 62, 79], ⟨456, true, (10789/62500)⟩⟩, ⟨.polynomial 115, [88, 109, 19], ⟨37, false, (150453/250000)⟩⟩, ⟨.polynomial 40, [23, 2, 47], ⟨37, true, (98611/250000)⟩⟩, ⟨.polynomial 41, [19, 111, 20], ⟨45, true, (189609/500000)⟩⟩]
def state73 : List Endpoint := [⟨45, true, (189609/500000)⟩, ⟨37, true, (98611/250000)⟩, ⟨37, false, (150453/250000)⟩, ⟨456, true, (10789/62500)⟩, ⟨67, true, (78681/500000)⟩, ⟨379, true, (137129/1000000)⟩, ⟨148, true, (279989/1000000)⟩, ⟨59, true, (149337/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [112, 4, 96], ⟨56, true, (171681/500000)⟩⟩, ⟨.polynomial 93, [0, 90, 111], ⟨568, false, (436971/1000000)⟩⟩, ⟨.polynomial 123, [114, 91, 21], ⟨78, false, (595377/1000000)⟩⟩, ⟨.polynomial 44, [27, 113, 97], ⟨18, true, (334299/1000000)⟩⟩, ⟨.polynomial 94, [114, 19, 12], ⟨89, true, (563249/1000000)⟩⟩, ⟨.polynomial 124, [2, 93, 98], ⟨89, false, (435209/500000)⟩⟩, ⟨.polynomial 116, [114, 113, 9], ⟨245, true, (11207/31250)⟩⟩, ⟨.polynomial 117, [17, 30, 15], ⟨289, true, (65067/125000)⟩⟩]
def state74 : List Endpoint := [⟨289, true, (65067/125000)⟩, ⟨245, true, (11207/31250)⟩, ⟨89, false, (435209/500000)⟩, ⟨89, true, (563249/1000000)⟩, ⟨18, true, (334299/1000000)⟩, ⟨78, false, (595377/1000000)⟩, ⟨568, false, (436971/1000000)⟩, ⟨56, true, (171681/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨289, true, (65067/125000)⟩, ⟨245, true, (11207/31250)⟩, ⟨89, false, (435209/500000)⟩, ⟨89, true, (563249/1000000)⟩, ⟨18, true, (334299/1000000)⟩, ⟨568, false, (436971/1000000)⟩, ⟨56, true, (171681/500000)⟩, ⟨45, true, (189609/500000)⟩, ⟨37, true, (98611/250000)⟩, ⟨37, false, (150453/250000)⟩, ⟨67, true, (78681/500000)⟩, ⟨379, true, (137129/1000000)⟩, ⟨148, true, (279989/1000000)⟩, ⟨59, true, (149337/1000000)⟩, ⟨234, true, (32507/200000)⟩, ⟨268, true, (6463/50000)⟩, ⟨146, true, (50007/250000)⟩, ⟨126, true, (19117/125000)⟩, ⟨346, true, (167433/1000000)⟩, ⟨356, true, (180271/1000000)⟩, ⟨69, true, (241733/1000000)⟩, ⟨279, true, (179529/1000000)⟩, ⟨38, true, (55533/500000)⟩, ⟨478, true, (88483/500000)⟩, ⟨578, true, (46239/250000)⟩, ⟨47, true, (169521/1000000)⟩, ⟨457, true, (116697/1000000)⟩, ⟨357, true, (85889/500000)⟩, ⟨36, true, (16097/125000)⟩, ⟨14, true, (105537/500000)⟩, ⟨157, true, (102737/1000000)⟩, ⟨345, true, (71717/500000)⟩, ⟨378, true, (80753/500000)⟩, ⟨358, true, (78971/500000)⟩, ⟨15, true, (8501/62500)⟩, ⟨149, true, (311507/1000000)⟩, ⟨139, true, (199199/500000)⟩, ⟨247, true, (8081/25000)⟩, ⟨237, true, (331439/1000000)⟩, ⟨48, true, (70337/200000)⟩, ⟨25, true, (425797/1000000)⟩, ⟨135, true, (177039/250000)⟩, ⟨249, true, (177169/250000)⟩, ⟨58, true, (149849/200000)⟩, ⟨167, true, (40663/250000)⟩, ⟨367, true, (54153/500000)⟩, ⟨137, true, (24057/62500)⟩, ⟨78, true, (20353/50000)⟩, ⟨56, false, (512161/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 45, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 60, 66, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 120, [18, 74, 16], ⟨134, true, (460461/1000000)⟩⟩, ⟨.polynomial 49, [28, 12, 68], ⟨359, true, (401907/1000000)⟩⟩, ⟨.polynomial 96, [28, 73, 32], ⟨145, true, (156217/500000)⟩⟩, ⟨.polynomial 52, [26, 73, 68], ⟨489, true, (181483/500000)⟩⟩, ⟨.polynomial 97, [34, 72, 48], ⟨156, true, (358389/1000000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (343783/500000)⟩⟩, ⟨.polynomial 58, [5], ⟨145, false, (539539/1000000)⟩⟩, ⟨.polynomial 100, [38], ⟨135, false, (428283/500000)⟩⟩]
def state75 : List Endpoint := [⟨135, false, (428283/500000)⟩, ⟨145, false, (539539/1000000)⟩, ⟨134, false, (343783/500000)⟩, ⟨156, true, (358389/1000000)⟩, ⟨489, true, (181483/500000)⟩, ⟨145, true, (156217/500000)⟩, ⟨359, true, (401907/1000000)⟩, ⟨134, true, (460461/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 100, [49], ⟨345, false, (72961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 28, 15, 37, 92, 45, 78], ⟨169, true, (42801/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 37, 94, 18, 32, 71], ⟨78, false, (37161/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 38, 95, 19, 45, 52], ⟨157, true, (51479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 39, 96, 20, 95, 48, 81], ⟨179, true, (62887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 58, 23, 41, 56, 46, 37], ⟨568, true, (270137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 87, 34, 42, 53, 89, 10], ⟨468, true, (41657/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [77, 88, 35, 43, 62, 47, 80], ⟨678, true, (150287/1000000)⟩⟩]
def state76 : List Endpoint := [⟨678, true, (150287/1000000)⟩, ⟨468, true, (41657/250000)⟩, ⟨568, true, (270137/1000000)⟩, ⟨179, true, (62887/500000)⟩, ⟨157, true, (51479/500000)⟩, ⟨78, false, (37161/62500)⟩, ⟨169, true, (42801/200000)⟩, ⟨345, false, (72961/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 84, 26, 100, 59, 2], ⟨578, true, (92551/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [65, 85, 27, 101, 21, 69, 83], ⟨178, false, (112759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 4, 100, 24, 79], ⟨56, false, (127549/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 101, 29, 106, 57, 100], ⟨236, true, (26059/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [77, 86, 35, 37, 57, 91, 43], ⟨467, true, (68861/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 87, 36, 38, 63, 56, 17], ⟨469, true, (370007/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [79, 88, 37, 39, 43, 9, 87], ⟨679, true, (109037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 18, 97, 42, 14, 16], ⟨456, false, (94331/250000)⟩⟩]
def state77 : List Endpoint := [⟨456, false, (94331/250000)⟩, ⟨679, true, (109037/1000000)⟩, ⟨469, true, (370007/1000000)⟩, ⟨467, true, (68861/500000)⟩, ⟨236, true, (26059/200000)⟩, ⟨56, false, (127549/250000)⟩, ⟨178, false, (112759/250000)⟩, ⟨578, true, (92551/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 12, 70, 51, 111, 64, 110], ⟨27, true, (242547/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 13, 96, 51, 64, 68, 29], ⟨78, true, (20457/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [79, 91, 96, 49, 55, 30, 109], ⟨17, true, (145677/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 92, 94, 10, 68, 76, 63], ⟨137, true, (6029/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [79, 93, 95, 11, 47, 78, 101], ⟨367, true, (27121/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [80, 94, 96, 12, 24, 95, 19], ⟨167, true, (81827/500000)⟩⟩, ⟨.polynomial 59, [1, 98], ⟨35, true, (354167/500000)⟩⟩, ⟨.polynomial 0, [99, 15], ⟨58, true, (750137/1000000)⟩⟩]
def state78 : List Endpoint := [⟨58, true, (750137/1000000)⟩, ⟨35, true, (354167/500000)⟩, ⟨167, true, (81827/500000)⟩, ⟨367, true, (27121/250000)⟩, ⟨137, true, (6029/15625)⟩, ⟨17, true, (145677/1000000)⟩, ⟨78, true, (20457/50000)⟩, ⟨27, true, (242547/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨58, true, (750137/1000000)⟩, ⟨35, true, (354167/500000)⟩, ⟨167, true, (81827/500000)⟩, ⟨367, true, (27121/250000)⟩, ⟨137, true, (6029/15625)⟩, ⟨17, true, (145677/1000000)⟩, ⟨78, true, (20457/50000)⟩, ⟨27, true, (242547/1000000)⟩, ⟨456, false, (94331/250000)⟩, ⟨679, true, (109037/1000000)⟩, ⟨469, true, (370007/1000000)⟩, ⟨467, true, (68861/500000)⟩, ⟨236, true, (26059/200000)⟩, ⟨56, false, (127549/250000)⟩, ⟨178, false, (112759/250000)⟩, ⟨678, true, (150287/1000000)⟩, ⟨468, true, (41657/250000)⟩, ⟨568, true, (270137/1000000)⟩, ⟨179, true, (62887/500000)⟩, ⟨157, true, (51479/500000)⟩, ⟨78, false, (37161/62500)⟩, ⟨169, true, (42801/200000)⟩, ⟨345, false, (72961/250000)⟩, ⟨135, false, (428283/500000)⟩, ⟨134, false, (343783/500000)⟩, ⟨489, true, (181483/500000)⟩, ⟨359, true, (401907/1000000)⟩, ⟨134, true, (460461/1000000)⟩, ⟨289, true, (65067/125000)⟩, ⟨245, true, (11207/31250)⟩, ⟨89, false, (435209/500000)⟩, ⟨89, true, (563249/1000000)⟩, ⟨18, true, (334299/1000000)⟩, ⟨568, false, (436971/1000000)⟩, ⟨56, true, (171681/500000)⟩, ⟨45, true, (189609/500000)⟩, ⟨67, true, (78681/500000)⟩, ⟨148, true, (279989/1000000)⟩, ⟨59, true, (149337/1000000)⟩, ⟨234, true, (32507/200000)⟩, ⟨268, true, (6463/50000)⟩, ⟨356, true, (180271/1000000)⟩, ⟨38, true, (55533/500000)⟩, ⟨47, true, (169521/1000000)⟩, ⟨357, true, (85889/500000)⟩, ⟨36, true, (16097/125000)⟩, ⟨345, true, (71717/500000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨127, false, (101972152119/250000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 51, 54, 57, 59, 60, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 60, [75, 9], ⟨249, true, (708887/1000000)⟩⟩, ⟨.polynomial 61, [4, 67], ⟨135, true, (354167/500000)⟩⟩, ⟨.polynomial 1, [9, 84, 78], ⟨25, true, (428547/1000000)⟩⟩, ⟨.polynomial 62, [48, 39, 6], ⟨37, true, (197311/500000)⟩⟩, ⟨.polynomial 63, [87, 84, 20], ⟨48, true, (88157/250000)⟩⟩, ⟨.polynomial 67, [17, 82, 46], ⟨235, true, (201783/500000)⟩⟩, ⟨.polynomial 68, [18, 81, 9], ⟨237, true, (331779/1000000)⟩⟩, ⟨.polynomial 69, [85, 82, 18], ⟨247, true, (161861/500000)⟩⟩]
def state79 : List Endpoint := [⟨247, true, (161861/500000)⟩, ⟨237, true, (331779/1000000)⟩, ⟨235, true, (201783/500000)⟩, ⟨48, true, (88157/250000)⟩, ⟨37, true, (197311/500000)⟩, ⟨25, true, (428547/1000000)⟩, ⟨135, true, (354167/500000)⟩, ⟨249, true, (708887/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 70, [83, 48, 23], ⟨278, true, (372547/1000000)⟩⟩, ⟨.polynomial 74, [81, 80, 30], ⟨139, true, (80001/200000)⟩⟩, ⟨.polynomial 75, [79, 78, 28], ⟨149, true, (155887/500000)⟩⟩, ⟨.polynomial 76, [30, 77, 13], ⟨156, true, (89903/250000)⟩⟩, ⟨.polynomial 77, [78, 77, 21], ⟨569, true, (295037/1000000)⟩⟩, ⟨.polynomial 5, [98, 13, 10, 55, 74], ⟨28, true, (135427/1000000)⟩⟩, ⟨.polynomial 7, [14, 95, 52, 46, 44], ⟨15, true, (137503/1000000)⟩⟩, ⟨.polynomial 11, [61, 62, 88, 13, 39], ⟨358, true, (158949/1000000)⟩⟩]
def state80 : List Endpoint := [⟨358, true, (158949/1000000)⟩, ⟨15, true, (137503/1000000)⟩, ⟨28, true, (135427/1000000)⟩, ⟨569, true, (295037/1000000)⟩, ⟨156, true, (89903/250000)⟩, ⟨149, true, (155887/500000)⟩, ⟨139, true, (80001/200000)⟩, ⟨278, true, (372547/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 12, [90, 63, 89, 20, 40], ⟨378, true, (80993/500000)⟩⟩, ⟨.polynomial 104, [56, 87, 46, 90, 39], ⟨248, true, (83037/500000)⟩⟩, ⟨.polynomial 105, [19, 88, 53, 2, 77], ⟨345, true, (2257/15625)⟩⟩, ⟨.polynomial 80, [4, 63, 101, 17, 80], ⟨157, true, (12909/125000)⟩⟩, ⟨.polynomial 18, [102, 37, 20, 86, 33], ⟨578, true, (92989/500000)⟩⟩, ⟨.polynomial 106, [55, 69, 101, 62, 54], ⟨36, true, (130043/1000000)⟩⟩, ⟨.polynomial 82, [56, 86, 102, 10, 55], ⟨16, true, (149613/1000000)⟩⟩, ⟨.polynomial 107, [101, 10, 100, 33, 31], ⟨269, true, (32783/200000)⟩⟩]
def state81 : List Endpoint := [⟨269, true, (32783/200000)⟩, ⟨16, true, (149613/1000000)⟩, ⟨36, true, (130043/1000000)⟩, ⟨578, true, (92989/500000)⟩, ⟨157, true, (12909/125000)⟩, ⟨345, true, (2257/15625)⟩, ⟨248, true, (83037/500000)⟩, ⟨378, true, (80993/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 83, [20, 100, 106, 17, 86], ⟨357, true, (43193/250000)⟩⟩, ⟨.polynomial 84, [68, 101, 107, 17, 87], ⟨457, true, (29329/250000)⟩⟩, ⟨.polynomial 108, [33, 95, 31, 18, 82], ⟨47, true, (85459/500000)⟩⟩, ⟨.polynomial 21, [19, 90, 18, 95, 81], ⟨478, true, (88797/500000)⟩⟩, ⟨.polynomial 118, [14, 12, 28, 107, 85], ⟨38, true, (27869/250000)⟩⟩, ⟨.polynomial 22, [28, 92, 57, 97, 80], ⟨279, true, (180211/1000000)⟩⟩, ⟨.polynomial 85, [97, 8, 20, 64, 56, 7, 53], ⟨69, true, (30583/125000)⟩⟩, ⟨.polynomial 111, [97, 2, 34, 31, 6, 111, 51], ⟨356, true, (181327/1000000)⟩⟩]
def state82 : List Endpoint := [⟨356, true, (181327/1000000)⟩, ⟨69, true, (30583/125000)⟩, ⟨279, true, (180211/1000000)⟩, ⟨38, true, (27869/250000)⟩, ⟨478, true, (88797/500000)⟩, ⟨47, true, (85459/500000)⟩, ⟨457, true, (29329/250000)⟩, ⟨357, true, (43193/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨356, true, (181327/1000000)⟩, ⟨69, true, (30583/125000)⟩, ⟨279, true, (180211/1000000)⟩, ⟨38, true, (27869/250000)⟩, ⟨478, true, (88797/500000)⟩, ⟨47, true, (85459/500000)⟩, ⟨457, true, (29329/250000)⟩, ⟨357, true, (43193/250000)⟩, ⟨269, true, (32783/200000)⟩, ⟨16, true, (149613/1000000)⟩, ⟨36, true, (130043/1000000)⟩, ⟨578, true, (92989/500000)⟩, ⟨157, true, (12909/125000)⟩, ⟨345, true, (2257/15625)⟩, ⟨248, true, (83037/500000)⟩, ⟨378, true, (80993/500000)⟩, ⟨358, true, (158949/1000000)⟩, ⟨15, true, (137503/1000000)⟩, ⟨156, true, (89903/250000)⟩, ⟨149, true, (155887/500000)⟩, ⟨139, true, (80001/200000)⟩, ⟨247, true, (161861/500000)⟩, ⟨237, true, (331779/1000000)⟩, ⟨235, true, (201783/500000)⟩, ⟨48, true, (88157/250000)⟩, ⟨25, true, (428547/1000000)⟩, ⟨135, true, (354167/500000)⟩, ⟨249, true, (708887/1000000)⟩, ⟨58, true, (750137/1000000)⟩, ⟨167, true, (81827/500000)⟩, ⟨367, true, (27121/250000)⟩, ⟨137, true, (6029/15625)⟩, ⟨78, true, (20457/50000)⟩, ⟨469, true, (370007/1000000)⟩, ⟨236, true, (26059/200000)⟩, ⟨56, false, (127549/250000)⟩, ⟨178, false, (112759/250000)⟩, ⟨568, true, (270137/1000000)⟩, ⟨179, true, (62887/500000)⟩, ⟨169, true, (42801/200000)⟩, ⟨134, false, (343783/500000)⟩, ⟨489, true, (181483/500000)⟩, ⟨134, true, (460461/1000000)⟩, ⟨89, true, (563249/1000000)⟩, ⟨56, true, (171681/500000)⟩, ⟨45, true, (189609/500000)⟩, ⟨148, true, (279989/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨289, false, (86659/100000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 42, 44, 45, 46, 49, 50, 53, 56, 57, 59, 63, 66, 67, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 119, [14, 70, 41, 34, 27, 48, 53], ⟨346, true, (83917/500000)⟩⟩, ⟨.polynomial 87, [85, 19, 24, 10, 26, 72, 61], ⟨126, true, (9641/62500)⟩⟩, ⟨.polynomial 88, [47, 65, 71, 11, 26, 20, 60], ⟨146, true, (40303/200000)⟩⟩, ⟨.polynomial 89, [87, 40, 26, 82, 28, 51, 63], ⟨268, true, (25999/200000)⟩⟩, ⟨.polynomial 90, [50, 74, 51, 37, 76, 43, 44], ⟨689, true, (3589/15625)⟩⟩, ⟨.polynomial 122, [22, 67, 71, 37, 85, 16, 41], ⟨59, true, (7553/50000)⟩⟩, ⟨.polynomial 36, [48, 68, 53, 73, 78, 44, 58], ⟨148, true, (4389/15625)⟩⟩, ⟨.polynomial 37, [33, 69, 54, 71, 23, 45, 57], ⟨379, true, (137353/1000000)⟩⟩]
def state83 : List Endpoint := [⟨379, true, (137353/1000000)⟩, ⟨148, true, (4389/15625)⟩, ⟨59, true, (7553/50000)⟩, ⟨689, true, (3589/15625)⟩, ⟨268, true, (25999/200000)⟩, ⟨146, true, (40303/200000)⟩, ⟨126, true, (9641/62500)⟩, ⟨346, true, (83917/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 38, [52, 70, 73, 51, 89, 3, 57], ⟨67, true, (79297/500000)⟩⟩, ⟨.polynomial 115, [69, 90, 16], ⟨37, false, (300409/500000)⟩⟩, ⟨.polynomial 40, [20, 1, 40], ⟨37, true, (397121/1000000)⟩⟩, ⟨.polynomial 41, [16, 92, 17], ⟨45, true, (190617/500000)⟩⟩, ⟨.polynomial 43, [93, 3, 77], ⟨56, true, (172297/500000)⟩⟩, ⟨.polynomial 93, [0, 71, 92], ⟨568, false, (435739/1000000)⟩⟩, ⟨.polynomial 123, [95, 72, 25], ⟨78, false, (118871/200000)⟩⟩, ⟨.polynomial 44, [24, 94, 78], ⟨18, true, (335613/1000000)⟩⟩]
def state84 : List Endpoint := [⟨18, true, (335613/1000000)⟩, ⟨78, false, (118871/200000)⟩, ⟨568, false, (435739/1000000)⟩, ⟨56, true, (172297/500000)⟩, ⟨45, true, (190617/500000)⟩, ⟨37, true, (397121/1000000)⟩, ⟨37, false, (300409/500000)⟩, ⟨67, true, (79297/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 94, [95, 17, 11], ⟨89, true, (1773/3125)⟩⟩, ⟨.polynomial 124, [2, 74, 79], ⟨89, false, (217349/250000)⟩⟩, ⟨.polynomial 117, [14, 26, 13], ⟨289, true, (261803/500000)⟩⟩, ⟨.polynomial 120, [18, 90, 16], ⟨134, true, (462349/1000000)⟩⟩, ⟨.polynomial 49, [27, 12, 84], ⟨359, true, (129/320)⟩⟩, ⟨.polynomial 96, [27, 89, 33], ⟨145, true, (78397/250000)⟩⟩, ⟨.polynomial 52, [26, 89, 84], ⟨489, true, (181797/500000)⟩⟩, ⟨.polynomial 97, [35, 88, 52], ⟨156, true, (179963/500000)⟩⟩]
def state85 : List Endpoint := [⟨156, true, (179963/500000)⟩, ⟨489, true, (181797/500000)⟩, ⟨145, true, (78397/250000)⟩, ⟨359, true, (129/320)⟩, ⟨134, true, (462349/1000000)⟩, ⟨289, true, (261803/500000)⟩, ⟨89, false, (217349/250000)⟩, ⟨89, true, (1773/3125)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 58, [2], ⟨134, false, (171603/250000)⟩⟩, ⟨.polynomial 58, [5], ⟨145, false, (537651/1000000)⟩⟩, ⟨.polynomial 100, [39], ⟨135, false, (13368/15625)⟩⟩, ⟨.polynomial 100, [53], ⟨345, false, (145833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 28, 15, 38, 108, 48, 94], ⟨169, true, (107539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [89, 36, 110, 18, 32, 87], ⟨78, false, (59353/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [90, 37, 111, 19, 47, 56], ⟨157, true, (10343/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 38, 112, 20, 111, 51, 97], ⟨179, true, (62973/500000)⟩⟩]
def state86 : List Endpoint := [⟨179, true, (62973/500000)⟩, ⟨157, true, (10343/100000)⟩, ⟨78, false, (59353/100000)⟩, ⟨169, true, (107539/500000)⟩, ⟨345, false, (145833/500000)⟩, ⟨135, false, (13368/15625)⟩, ⟨145, false, (537651/1000000)⟩, ⟨134, false, (171603/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 62, 23, 42, 60, 48, 43], ⟨568, true, (33943/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 103, 34, 43, 57, 105, 10], ⟨468, true, (167269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 104, 35, 44, 66, 49, 96], ⟨678, true, (9433/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 100, 26, 116, 63, 2], ⟨578, true, (93117/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [71, 101, 27, 117, 20, 86, 99], ⟨178, false, (449337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [95, 4, 116, 24, 95], ⟨56, false, (508789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 3, 117, 29, 122, 60, 116], ⟨236, true, (65207/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [94, 102, 35, 37, 60, 107, 43], ⟨467, true, (34513/250000)⟩⟩]
def state87 : List Endpoint := [⟨467, true, (34513/250000)⟩, ⟨236, true, (65207/500000)⟩, ⟨56, false, (508789/1000000)⟩, ⟨178, false, (449337/1000000)⟩, ⟨578, true, (93117/500000)⟩, ⟨678, true, (9433/62500)⟩, ⟨468, true, (167269/1000000)⟩, ⟨568, true, (33943/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨467, true, (34513/250000)⟩, ⟨236, true, (65207/500000)⟩, ⟨56, false, (508789/1000000)⟩, ⟨178, false, (449337/1000000)⟩, ⟨578, true, (93117/500000)⟩, ⟨678, true, (9433/62500)⟩, ⟨468, true, (167269/1000000)⟩, ⟨568, true, (33943/125000)⟩, ⟨179, true, (62973/500000)⟩, ⟨157, true, (10343/100000)⟩, ⟨78, false, (59353/100000)⟩, ⟨169, true, (107539/500000)⟩, ⟨345, false, (145833/500000)⟩, ⟨135, false, (13368/15625)⟩, ⟨145, false, (537651/1000000)⟩, ⟨134, false, (171603/250000)⟩, ⟨156, true, (179963/500000)⟩, ⟨489, true, (181797/500000)⟩, ⟨359, true, (129/320)⟩, ⟨134, true, (462349/1000000)⟩, ⟨289, true, (261803/500000)⟩, ⟨89, false, (217349/250000)⟩, ⟨89, true, (1773/3125)⟩, ⟨18, true, (335613/1000000)⟩, ⟨568, false, (435739/1000000)⟩, ⟨56, true, (172297/500000)⟩, ⟨45, true, (190617/500000)⟩, ⟨67, true, (79297/500000)⟩, ⟨148, true, (4389/15625)⟩, ⟨59, true, (7553/50000)⟩, ⟨268, true, (25999/200000)⟩, ⟨126, true, (9641/62500)⟩, ⟨356, true, (181327/1000000)⟩, ⟨279, true, (180211/1000000)⟩, ⟨38, true, (27869/250000)⟩, ⟨47, true, (85459/500000)⟩, ⟨457, true, (29329/250000)⟩, ⟨357, true, (43193/250000)⟩, ⟨36, true, (130043/1000000)⟩, ⟨345, true, (2257/15625)⟩, ⟨149, true, (155887/500000)⟩, ⟨139, true, (80001/200000)⟩, ⟨48, true, (88157/250000)⟩, ⟨25, true, (428547/1000000)⟩, ⟨135, true, (354167/500000)⟩, ⟨249, true, (708887/1000000)⟩, ⟨58, true, (750137/1000000)⟩, ⟨137, true, (6029/15625)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (15588687667/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33, 34, 36, 38, 40, 42, 43, 45, 46, 47, 50, 53, 59, 60, 64, 65, 66, 67, 68, 71, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [55, 63, 30, 31, 45, 40, 17], ⟨469, true, (370429/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [56, 64, 31, 32, 34, 9, 63], ⟨679, true, (109181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 18, 73, 34, 14, 16], ⟨456, false, (375723/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 12, 50, 40, 87, 46, 86], ⟨27, true, (61083/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 13, 72, 40, 46, 50, 27], ⟨78, true, (102647/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 67, 69, 9, 49, 53, 46], ⟨137, true, (96623/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 68, 70, 10, 38, 55, 76], ⟨367, true, (108631/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 69, 71, 11, 23, 70, 18], ⟨167, true, (82187/500000)⟩⟩]
def state88 : List Endpoint := [⟨167, true, (82187/500000)⟩, ⟨367, true, (108631/1000000)⟩, ⟨137, true, (96623/250000)⟩, ⟨78, true, (102647/250000)⟩, ⟨27, true, (61083/250000)⟩, ⟨456, false, (375723/1000000)⟩, ⟨679, true, (109181/1000000)⟩, ⟨469, true, (370429/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 59, [1, 73], ⟨35, true, (708481/1000000)⟩⟩, ⟨.polynomial 0, [74, 14], ⟨58, true, (375389/500000)⟩⟩, ⟨.polynomial 60, [84, 8], ⟨249, true, (709031/1000000)⟩⟩, ⟨.polynomial 61, [4, 76], ⟨135, true, (708481/1000000)⟩⟩, ⟨.polynomial 1, [8, 93, 87], ⟨25, true, (107583/250000)⟩⟩, ⟨.polynomial 62, [51, 40, 6], ⟨37, true, (99317/250000)⟩⟩, ⟨.polynomial 63, [96, 93, 20], ⟨48, true, (353269/1000000)⟩⟩, ⟨.polynomial 67, [16, 91, 47], ⟨235, true, (404741/1000000)⟩⟩]
def state89 : List Endpoint := [⟨235, true, (404741/1000000)⟩, ⟨48, true, (353269/1000000)⟩, ⟨37, true, (99317/250000)⟩, ⟨25, true, (107583/250000)⟩, ⟨135, true, (708481/1000000)⟩, ⟨249, true, (709031/1000000)⟩, ⟨58, true, (375389/500000)⟩, ⟨35, true, (708481/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 68, [17, 90, 9], ⟨237, true, (66409/200000)⟩⟩, ⟨.polynomial 69, [94, 91, 17], ⟨247, true, (81013/250000)⟩⟩, ⟨.polynomial 70, [92, 48, 23], ⟨278, true, (373923/1000000)⟩⟩, ⟨.polynomial 74, [90, 89, 30], ⟨139, true, (200539/500000)⟩⟩, ⟨.polynomial 75, [88, 87, 28], ⟨149, true, (155973/500000)⟩⟩, ⟨.polynomial 76, [30, 86, 13], ⟨156, true, (90201/250000)⟩⟩, ⟨.polynomial 77, [87, 86, 20], ⟨569, true, (295181/1000000)⟩⟩, ⟨.polynomial 5, [107, 13, 10, 57, 83], ⟨28, true, (16991/125000)⟩⟩]
def state90 : List Endpoint := [⟨28, true, (16991/125000)⟩, ⟨569, true, (295181/1000000)⟩, ⟨156, true, (90201/250000)⟩, ⟨149, true, (155973/500000)⟩, ⟨139, true, (200539/500000)⟩, ⟨278, true, (373923/1000000)⟩, ⟨247, true, (81013/250000)⟩, ⟨237, true, (66409/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 7, [14, 104, 53, 47, 45], ⟨15, true, (1109/8000)⟩⟩, ⟨.polynomial 11, [64, 73, 97, 13, 40], ⟨358, true, (159683/1000000)⟩⟩, ⟨.polynomial 12, [99, 74, 98, 20, 41], ⟨378, true, (20293/125000)⟩⟩, ⟨.polynomial 105, [18, 96, 53, 1, 85], ⟨345, true, (145151/1000000)⟩⟩, ⟨.polynomial 80, [3, 65, 109, 16, 88], ⟨157, true, (103669/1000000)⟩⟩, ⟨.polynomial 18, [110, 36, 19, 94, 31], ⟨578, true, (186867/1000000)⟩⟩, ⟨.polynomial 106, [55, 79, 109, 62, 54], ⟨36, true, (65483/500000)⟩⟩, ⟨.polynomial 82, [56, 94, 110, 9, 55], ⟨16, true, (150553/1000000)⟩⟩]
def state91 : List Endpoint := [⟨16, true, (150553/1000000)⟩, ⟨36, true, (65483/500000)⟩, ⟨578, true, (186867/1000000)⟩, ⟨157, true, (103669/1000000)⟩, ⟨345, true, (145151/1000000)⟩, ⟨378, true, (20293/125000)⟩, ⟨358, true, (159683/1000000)⟩, ⟨15, true, (1109/8000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨16, true, (150553/1000000)⟩, ⟨36, true, (65483/500000)⟩, ⟨578, true, (186867/1000000)⟩, ⟨157, true, (103669/1000000)⟩, ⟨345, true, (145151/1000000)⟩, ⟨378, true, (20293/125000)⟩, ⟨358, true, (159683/1000000)⟩, ⟨15, true, (1109/8000)⟩, ⟨28, true, (16991/125000)⟩, ⟨569, true, (295181/1000000)⟩, ⟨156, true, (90201/250000)⟩, ⟨149, true, (155973/500000)⟩, ⟨139, true, (200539/500000)⟩, ⟨278, true, (373923/1000000)⟩, ⟨247, true, (81013/250000)⟩, ⟨237, true, (66409/200000)⟩, ⟨235, true, (404741/1000000)⟩, ⟨48, true, (353269/1000000)⟩, ⟨37, true, (99317/250000)⟩, ⟨25, true, (107583/250000)⟩, ⟨135, true, (708481/1000000)⟩, ⟨249, true, (709031/1000000)⟩, ⟨58, true, (375389/500000)⟩, ⟨167, true, (82187/500000)⟩, ⟨367, true, (108631/1000000)⟩, ⟨137, true, (96623/250000)⟩, ⟨78, true, (102647/250000)⟩, ⟨456, false, (375723/1000000)⟩, ⟨469, true, (370429/1000000)⟩, ⟨56, false, (508789/1000000)⟩, ⟨178, false, (449337/1000000)⟩, ⟨568, true, (33943/125000)⟩, ⟨179, true, (62973/500000)⟩, ⟨78, false, (59353/100000)⟩, ⟨169, true, (107539/500000)⟩, ⟨135, false, (13368/15625)⟩, ⟨134, false, (171603/250000)⟩, ⟨359, true, (129/320)⟩, ⟨134, true, (462349/1000000)⟩, ⟨289, true, (261803/500000)⟩, ⟨89, true, (1773/3125)⟩, ⟨56, true, (172297/500000)⟩, ⟨148, true, (4389/15625)⟩, ⟨47, true, (85459/500000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨379, false, (294301247947/1000000000000)⟩, ⟨279, false, (364611/1000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨79, false, (368040930183/1000000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 34, 35, 39, 40, 42, 43, 45, 47, 50, 51, 52, 54, 57, 60, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 107, [71, 9, 70, 28, 27], ⟨269, true, (164753/1000000)⟩⟩, ⟨.polynomial 83, [19, 70, 76, 16, 58], ⟨357, true, (34693/200000)⟩⟩, ⟨.polynomial 84, [45, 71, 77, 16, 59], ⟨457, true, (117727/1000000)⟩⟩, ⟨.polynomial 21, [17, 61, 16, 66, 53], ⟨478, true, (178029/1000000)⟩⟩, ⟨.polynomial 118, [12, 10, 26, 76, 56], ⟨38, true, (111767/1000000)⟩⟩, ⟨.polynomial 22, [26, 63, 44, 68, 53], ⟨279, true, (180683/1000000)⟩⟩, ⟨.polynomial 85, [68, 7, 18, 47, 43, 6, 41], ⟨69, true, (123359/500000)⟩⟩, ⟨.polynomial 111, [68, 2, 31, 29, 5, 80, 40], ⟨356, true, (22763/125000)⟩⟩]
def state92 : List Endpoint := [⟨356, true, (22763/125000)⟩, ⟨69, true, (123359/500000)⟩, ⟨279, true, (180683/1000000)⟩, ⟨38, true, (111767/1000000)⟩, ⟨478, true, (178029/1000000)⟩, ⟨457, true, (117727/1000000)⟩, ⟨357, true, (34693/200000)⟩, ⟨269, true, (164753/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 87, [86, 18, 24, 8, 27, 74, 64], ⟨126, true, (77609/500000)⟩⟩, ⟨.polynomial 89, [87, 40, 25, 82, 28, 54, 65], ⟨268, true, (130513/1000000)⟩⟩, ⟨.polynomial 90, [52, 75, 54, 38, 77, 44, 46], ⟨689, true, (28817/125000)⟩⟩, ⟨.polynomial 122, [18, 69, 73, 37, 85, 13, 41], ⟨59, true, (152347/1000000)⟩⟩, ⟨.polynomial 36, [50, 70, 56, 75, 79, 44, 61], ⟨148, true, (281547/1000000)⟩⟩, ⟨.polynomial 38, [54, 71, 74, 53, 88, 2, 59], ⟨67, true, (159457/1000000)⟩⟩, ⟨.polynomial 115, [70, 89, 12], ⟨37, false, (4801/8000)⟩⟩, ⟨.polynomial 40, [16, 1, 39], ⟨37, true, (199527/500000)⟩⟩]
def state93 : List Endpoint := [⟨37, true, (199527/500000)⟩, ⟨37, false, (4801/8000)⟩, ⟨67, true, (159457/1000000)⟩, ⟨148, true, (281547/1000000)⟩, ⟨59, true, (152347/1000000)⟩, ⟨689, true, (28817/125000)⟩, ⟨268, true, (130513/1000000)⟩, ⟨126, true, (77609/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 43, [91, 2, 77], ⟨56, true, (345457/1000000)⟩⟩, ⟨.polynomial 93, [0, 71, 90], ⟨568, false, (108719/250000)⟩⟩, ⟨.polynomial 123, [93, 72, 20], ⟨78, false, (296733/500000)⟩⟩, ⟨.polynomial 44, [19, 92, 78], ⟨18, true, (336553/1000000)⟩⟩, ⟨.polynomial 94, [93, 13, 9], ⟨89, true, (285127/500000)⟩⟩, ⟨.polynomial 124, [2, 74, 79], ⟨89, false, (868507/1000000)⟩⟩, ⟨.polynomial 117, [12, 21, 11], ⟨289, true, (262901/500000)⟩⟩, ⟨.polynomial 96, [20, 87, 26], ⟨145, true, (78599/250000)⟩⟩]
def state94 : List Endpoint := [⟨145, true, (78599/250000)⟩, ⟨289, true, (262901/500000)⟩, ⟨89, false, (868507/1000000)⟩, ⟨89, true, (285127/500000)⟩, ⟨18, true, (336553/1000000)⟩, ⟨78, false, (296733/500000)⟩, ⟨568, false, (108719/250000)⟩, ⟨56, true, (345457/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨145, true, (78599/250000)⟩, ⟨289, true, (262901/500000)⟩, ⟨89, false, (868507/1000000)⟩, ⟨89, true, (285127/500000)⟩, ⟨18, true, (336553/1000000)⟩, ⟨568, false, (108719/250000)⟩, ⟨56, true, (345457/1000000)⟩, ⟨37, true, (199527/500000)⟩, ⟨37, false, (4801/8000)⟩, ⟨67, true, (159457/1000000)⟩, ⟨148, true, (281547/1000000)⟩, ⟨59, true, (152347/1000000)⟩, ⟨268, true, (130513/1000000)⟩, ⟨126, true, (77609/500000)⟩, ⟨356, true, (22763/125000)⟩, ⟨69, true, (123359/500000)⟩, ⟨279, true, (180683/1000000)⟩, ⟨38, true, (111767/1000000)⟩, ⟨478, true, (178029/1000000)⟩, ⟨357, true, (34693/200000)⟩, ⟨36, true, (65483/500000)⟩, ⟨578, true, (186867/1000000)⟩, ⟨157, true, (103669/1000000)⟩, ⟨345, true, (145151/1000000)⟩, ⟨378, true, (20293/125000)⟩, ⟨358, true, (159683/1000000)⟩, ⟨15, true, (1109/8000)⟩, ⟨149, true, (155973/500000)⟩, ⟨139, true, (200539/500000)⟩, ⟨237, true, (66409/200000)⟩, ⟨48, true, (353269/1000000)⟩, ⟨25, true, (107583/250000)⟩, ⟨135, true, (708481/1000000)⟩, ⟨249, true, (709031/1000000)⟩, ⟨58, true, (375389/500000)⟩, ⟨167, true, (82187/500000)⟩, ⟨367, true, (108631/1000000)⟩, ⟨137, true, (96623/250000)⟩, ⟨78, true, (102647/250000)⟩, ⟨56, false, (508789/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨58, false, (873333/1000000)⟩, ⟨39, false, (9986366107/12500000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29, 30, 31, 35, 36, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 53, 68, 69, 70, 71, 72, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 52, [18, 56, 51], ⟨489, true, (364029/1000000)⟩⟩, ⟨.polynomial 97, [23, 55, 36], ⟨156, true, (361043/1000000)⟩⟩, ⟨.polynomial 58, [2], ⟨134, false, (171401/250000)⟩⟩, ⟨.polynomial 100, [26], ⟨135, false, (854849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 18, 10, 24, 70, 32, 59], ⟨169, true, (53953/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 24, 72, 12, 22, 52], ⟨78, false, (592801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [55, 25, 73, 13, 32, 38], ⟨157, true, (5189/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 26, 74, 14, 73, 35, 62], ⟨179, true, (63031/500000)⟩⟩]
def state95 : List Endpoint := [⟨179, true, (63031/500000)⟩, ⟨157, true, (5189/50000)⟩, ⟨78, false, (592801/1000000)⟩, ⟨169, true, (53953/250000)⟩, ⟨135, false, (854849/1000000)⟩, ⟨134, false, (171401/250000)⟩, ⟨156, true, (361043/1000000)⟩, ⟨489, true, (364029/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 44, 17, 28, 42, 33, 29], ⟨568, true, (272611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 67, 24, 29, 39, 69, 8], ⟨468, true, (167727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [58, 68, 25, 30, 48, 34, 61], ⟨678, true, (18923/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [50, 65, 20, 78, 45, 2], ⟨578, true, (93531/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 3, 77, 18, 59], ⟨56, false, (253861/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 2, 78, 22, 83, 42, 77], ⟨236, true, (130501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [59, 66, 26, 27, 47, 41, 13], ⟨469, true, (92679/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [60, 67, 27, 28, 31, 7, 66], ⟨679, true, (683/6250)⟩⟩]
def state96 : List Endpoint := [⟨679, true, (683/6250)⟩, ⟨469, true, (92679/250000)⟩, ⟨236, true, (130501/1000000)⟩, ⟨56, false, (253861/500000)⟩, ⟨578, true, (93531/500000)⟩, ⟨678, true, (18923/125000)⟩, ⟨468, true, (167727/1000000)⟩, ⟨568, true, (272611/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 9, 53, 35, 86, 47, 85], ⟨27, true, (245513/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 68, 70, 5, 31, 58, 75], ⟨367, true, (108739/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [60, 69, 71, 6, 16, 70, 13], ⟨167, true, (20611/125000)⟩⟩, ⟨.polynomial 59, [1, 73], ⟨35, true, (708589/1000000)⟩⟩, ⟨.polynomial 0, [74, 9], ⟨58, true, (375617/500000)⟩⟩, ⟨.polynomial 60, [82, 5], ⟨249, true, (70913/100000)⟩⟩, ⟨.polynomial 61, [4, 76], ⟨135, true, (708589/1000000)⟩⟩, ⟨.polynomial 1, [6, 90, 85], ⟨25, true, (431513/1000000)⟩⟩]
def state97 : List Endpoint := [⟨25, true, (431513/1000000)⟩, ⟨135, true, (708589/1000000)⟩, ⟨249, true, (70913/100000)⟩, ⟨58, true, (375617/500000)⟩, ⟨35, true, (708589/1000000)⟩, ⟨167, true, (20611/125000)⟩, ⟨367, true, (108739/1000000)⟩, ⟨27, true, (245513/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨25, true, (431513/1000000)⟩, ⟨135, true, (708589/1000000)⟩, ⟨249, true, (70913/100000)⟩, ⟨58, true, (375617/500000)⟩, ⟨35, true, (708589/1000000)⟩, ⟨167, true, (20611/125000)⟩, ⟨367, true, (108739/1000000)⟩, ⟨469, true, (92679/250000)⟩, ⟨236, true, (130501/1000000)⟩, ⟨56, false, (253861/500000)⟩, ⟨468, true, (167727/1000000)⟩, ⟨568, true, (272611/1000000)⟩, ⟨179, true, (63031/500000)⟩, ⟨157, true, (5189/50000)⟩, ⟨78, false, (592801/1000000)⟩, ⟨169, true, (53953/250000)⟩, ⟨134, false, (171401/250000)⟩, ⟨289, true, (262901/500000)⟩, ⟨89, false, (868507/1000000)⟩, ⟨89, true, (285127/500000)⟩, ⟨18, true, (336553/1000000)⟩, ⟨568, false, (108719/250000)⟩, ⟨56, true, (345457/1000000)⟩, ⟨67, true, (159457/1000000)⟩, ⟨148, true, (281547/1000000)⟩, ⟨59, true, (152347/1000000)⟩, ⟨356, true, (22763/125000)⟩, ⟨38, true, (111767/1000000)⟩, ⟨357, true, (34693/200000)⟩, ⟨36, true, (65483/500000)⟩, ⟨345, true, (145151/1000000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨158, false, (10376071839/12500000000)⟩, ⟨489, false, (39653425013/62500000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨258, false, (81890874119/100000000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨27, false, (391006472413/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 33, 34, 35, 38, 41, 43, 44, 47, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 62, [29, 23, 6], ⟨37, true, (199581/500000)⟩⟩, ⟨.polynomial 63, [58, 55, 11], ⟨48, true, (353727/1000000)⟩⟩, ⟨.polynomial 67, [10, 54, 28], ⟨235, true, (81121/200000)⟩⟩, ⟨.polynomial 68, [11, 53, 9], ⟨237, true, (4153/12500)⟩⟩, ⟨.polynomial 74, [52, 51, 19], ⟨139, true, (100453/250000)⟩⟩, ⟨.polynomial 75, [51, 50, 17], ⟨149, true, (156031/500000)⟩⟩, ⟨.polynomial 76, [19, 49, 11], ⟨156, true, (90417/250000)⟩⟩, ⟨.polynomial 5, [66, 10, 7, 34, 45], ⟨28, true, (136273/1000000)⟩⟩]
def state98 : List Endpoint := [⟨28, true, (136273/1000000)⟩, ⟨156, true, (90417/250000)⟩, ⟨149, true, (156031/500000)⟩, ⟨139, true, (100453/250000)⟩, ⟨237, true, (4153/12500)⟩, ⟨235, true, (81121/200000)⟩, ⟨48, true, (353727/1000000)⟩, ⟨37, true, (199581/500000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 7, [11, 63, 33, 28, 26], ⟨15, true, (139477/1000000)⟩⟩, ⟨.polynomial 11, [39, 40, 58, 10, 25], ⟨358, true, (40049/250000)⟩⟩, ⟨.polynomial 80, [1, 38, 66, 11, 48], ⟨157, true, (51981/500000)⟩⟩, ⟨.polynomial 18, [67, 22, 14, 54, 20], ⟨578, true, (93769/500000)⟩⟩, ⟨.polynomial 106, [34, 44, 66, 38, 33], ⟨36, true, (16453/125000)⟩⟩, ⟨.polynomial 82, [35, 54, 67, 6, 34], ⟨16, true, (151221/1000000)⟩⟩, ⟨.polynomial 83, [13, 65, 70, 10, 53], ⟨357, true, (86981/500000)⟩⟩, ⟨.polynomial 118, [7, 5, 18, 68, 52], ⟨38, true, (27993/250000)⟩⟩]
def state99 : List Endpoint := [⟨38, true, (27993/250000)⟩, ⟨357, true, (86981/500000)⟩, ⟨16, true, (151221/1000000)⟩, ⟨36, true, (16453/125000)⟩, ⟨578, true, (93769/500000)⟩, ⟨157, true, (51981/500000)⟩, ⟨358, true, (40049/250000)⟩, ⟨15, true, (139477/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 22, [18, 56, 33, 61, 51], ⟨279, true, (181019/1000000)⟩⟩, ⟨.polynomial 111, [60, 1, 23, 20, 2, 71, 31], ⟨356, true, (91329/500000)⟩⟩, ⟨.polynomial 87, [77, 11, 15, 4, 18, 66, 56], ⟨126, true, (1559/10000)⟩⟩, ⟨.polynomial 89, [78, 30, 16, 73, 19, 51, 57], ⟨268, true, (130879/1000000)⟩⟩, ⟨.polynomial 90, [44, 67, 51, 27, 69, 35, 36], ⟨689, true, (231123/1000000)⟩⟩, ⟨.polynomial 37, [22, 61, 52, 63, 11, 33, 55], ⟨379, true, (68813/500000)⟩⟩, ⟨.polynomial 38, [44, 62, 65, 41, 78, 1, 55], ⟨67, true, (160063/1000000)⟩⟩, ⟨.polynomial 115, [61, 79, 8], ⟨37, false, (149907/250000)⟩⟩]
def state100 : List Endpoint := [⟨37, false, (149907/250000)⟩, ⟨67, true, (160063/1000000)⟩, ⟨379, true, (68813/500000)⟩, ⟨689, true, (231123/1000000)⟩, ⟨268, true, (130879/1000000)⟩, ⟨126, true, (1559/10000)⟩, ⟨356, true, (91329/500000)⟩, ⟨279, true, (181019/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨37, false, (149907/250000)⟩, ⟨67, true, (160063/1000000)⟩, ⟨379, true, (68813/500000)⟩, ⟨268, true, (130879/1000000)⟩, ⟨126, true, (1559/10000)⟩, ⟨356, true, (91329/500000)⟩, ⟨279, true, (181019/1000000)⟩, ⟨357, true, (86981/500000)⟩, ⟨16, true, (151221/1000000)⟩, ⟨36, true, (16453/125000)⟩, ⟨578, true, (93769/500000)⟩, ⟨157, true, (51981/500000)⟩, ⟨358, true, (40049/250000)⟩, ⟨15, true, (139477/1000000)⟩, ⟨149, true, (156031/500000)⟩, ⟨139, true, (100453/250000)⟩, ⟨237, true, (4153/12500)⟩, ⟨48, true, (353727/1000000)⟩, ⟨135, true, (708589/1000000)⟩, ⟨249, true, (70913/100000)⟩, ⟨58, true, (375617/500000)⟩, ⟨35, true, (708589/1000000)⟩, ⟨167, true, (20611/125000)⟩, ⟨367, true, (108739/1000000)⟩, ⟨236, true, (130501/1000000)⟩, ⟨56, false, (253861/500000)⟩, ⟨138, true, (30267/100000)⟩, ⟨368, true, (11667/100000)⟩, ⟨589, false, (66633364377/100000000000)⟩, ⟨128, false, (76591715603/100000000000)⟩, ⟨35, false, (86659/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 25, 26, 27, 28, 29, 30, 32, 33, 55, 56, 57, 60, 62, 64, 65, 66, 67, 68, 71, 73, 74, 76, 77, 78, 79, 80, 82, 83] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 40, [9, 1, 23], ⟨37, true, (200213/500000)⟩⟩, ⟨.polynomial 43, [44, 2, 35], ⟨56, true, (346063/1000000)⟩⟩, ⟨.polynomial 44, [10, 43, 34], ⟨18, true, (337221/1000000)⟩⟩, ⟨.polynomial 46, [27, 42, 8], ⟨235, true, (406159/1000000)⟩⟩, ⟨.polynomial 97, [15, 38, 26], ⟨156, true, (7237/20000)⟩⟩, ⟨.polynomial 100, [23], ⟨345, false, (291411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [36, 13, 49, 5, 19, 24], ⟨157, true, (52021/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 14, 50, 6, 49, 22, 42], ⟨179, true, (6307/50000)⟩⟩]
def state101 : List Endpoint := [⟨179, true, (6307/50000)⟩, ⟨157, true, (52021/500000)⟩, ⟨345, false, (291411/1000000)⟩, ⟨156, true, (7237/20000)⟩, ⟨235, true, (406159/1000000)⟩, ⟨18, true, (337221/1000000)⟩, ⟨56, true, (346063/1000000)⟩, ⟨37, true, (200213/500000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 31, 9, 17, 28, 20, 18], ⟨568, true, (273379/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [34, 43, 10, 52, 29, 0], ⟨578, true, (187679/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [39, 42, 13, 14, 16, 2, 41], ⟨679, true, (2187/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 42, 44, 1, 29, 37, 26], ⟨137, true, (24203/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 43, 45, 2, 17, 39, 48], ⟨367, true, (108817/1000000)⟩⟩]
def state102 : List Endpoint := [⟨367, true, (108817/1000000)⟩, ⟨137, true, (24203/62500)⟩, ⟨679, true, (2187/20000)⟩, ⟨578, true, (187679/1000000)⟩, ⟨568, true, (273379/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-708589/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-353727/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-375617/500000),[])]
def factor5 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-337221/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-406159/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-70913/100000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [((-708589/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-156031/500000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-7237/20000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-4153/12500),[])]
def factor15 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-24203/62500),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-52021/500000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-108817/1000000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-2187/20000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-346063/1000000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-68813/500000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨35, true, (708589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((708589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (353727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((353727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (375617/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((375617/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (337221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((337221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨235, true, (406159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((406159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (70913/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((70913/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (291411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((291411/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (156031/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((156031/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (7237/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((7237/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (4153/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((4153/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (24203/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((24203/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (52021/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((52021/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (108817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((108817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (2187/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((2187/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (346063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((346063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (68813/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((68813/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((129691/1000000),(224939/500000)), ((28433/200000),(434187/1000000)), ((582687/1000000),(171567/200000)), ((482883/1000000),(783859/1000000)), ((548007/1000000),(171567/200000)), ((482883/1000000),(783859/1000000)), ((324977/1000000),(617321/1000000)), ((111329/500000),(7478/15625)), ((37083/100000),(498021/1000000)), ((326217/500000),(195029/250000)), ((215663/250000),1), ((129691/1000000),(34851/100000)), ((28433/200000),(79157/250000)), ((51623/62500),1)]

def box0 : Box := [((31711/250000),(97309/200000)), ((133443/1000000),(463753/1000000)), ((549353/1000000),(86659/100000)), ((475909/1000000),(411883/500000)), ((6373/12500),(86659/100000)), ((92813/200000),(411883/500000)), ((308627/1000000),(79743/125000)), ((219499/1000000),(547143/1000000)), ((157937/500000),(498021/1000000)), ((157027/250000),(161209/200000)), ((855371/1000000),1), ((126667/1000000),(182991/500000)), ((13341/100000),(33227/100000)), ((804937/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31711/250000)⟩, ⟨1,1,true,(133443/1000000)⟩, ⟨2,2,true,(549353/1000000)⟩, ⟨3,3,true,(475909/1000000)⟩, ⟨4,10,true,(855371/1000000)⟩, ⟨4,11,false,(182991/500000)⟩, ⟨5,0,false,(97309/200000)⟩, ⟨5,5,true,(92813/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31711/250000),(97309/200000)), ((133443/1000000),(460431/1000000)), ((549353/1000000),(173311/200000)), ((475909/1000000),(411883/500000)), ((53463/100000),(86659/100000)), ((92813/200000),(793447/1000000)), ((308627/1000000),(79743/125000)), ((219499/1000000),(263973/500000)), ((157937/500000),(498021/1000000)), ((157027/250000),(161209/200000)), ((855371/1000000),1), ((2537/20000),(182991/500000)), ((133443/1000000),(33227/100000)), ((203759/250000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(133443/1000000)⟩, ⟨7,11,true,(2537/20000)⟩, ⟨8,1,false,(460431/1000000)⟩, ⟨9,13,true,(203759/250000)⟩, ⟨10,2,false,(173311/200000)⟩, ⟨11,4,true,(53463/100000)⟩, ⟨12,5,false,(793447/1000000)⟩, ⟨13,7,false,(263973/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31711/250000),(97309/200000)), ((133443/1000000),(45437/100000)), ((549353/1000000),(173311/200000)), ((475909/1000000),(411883/500000)), ((53463/100000),(86659/100000)), ((92813/200000),(793447/1000000)), ((308627/1000000),(627051/1000000)), ((219499/1000000),(15739/31250)), ((172663/500000),(498021/1000000)), ((322121/500000),(790889/1000000)), ((855371/1000000),1), ((2537/20000),(182991/500000)), ((133443/1000000),(33227/100000)), ((203759/250000),1)]
def cutGroup2 : List Cut := [⟨14,1,false,(45437/100000)⟩, ⟨15,9,true,(322121/500000)⟩, ⟨16,9,false,(198023/250000)⟩, ⟨17,6,false,(627051/1000000)⟩, ⟨18,8,true,(32021/100000)⟩, ⟨19,7,false,(15739/31250)⟩, ⟨20,8,true,(172663/500000)⟩, ⟨20,9,false,(790889/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15857/125000),(97309/200000)), ((133443/1000000),(45437/100000)), ((549353/1000000),(430243/500000)), ((475909/1000000),(793447/1000000)), ((53463/100000),(173311/200000)), ((475909/1000000),(793447/1000000)), ((314641/1000000),(627051/1000000)), ((43969/200000),(15739/31250)), ((172663/500000),(498021/1000000)), ((322121/500000),(790889/1000000)), ((855371/1000000),1), ((2537/20000),(182991/500000)), ((133443/1000000),(8061/25000)), ((203759/250000),1)]
def cutGroup3 : List Cut := [⟨21,7,true,(43969/200000)⟩, ⟨22,6,true,(314641/1000000)⟩, ⟨23,12,false,(8061/25000)⟩, ⟨24,3,false,(793447/1000000)⟩, ⟨24,5,true,(475909/1000000)⟩, ⟨25,4,false,(173311/200000)⟩, ⟨26,0,true,(15857/125000)⟩, ⟨27,2,false,(430243/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((4031/31250),(97309/200000)), ((34991/250000),(45437/100000)), ((141163/250000),(430243/500000)), ((479567/1000000),(793447/1000000)), ((53463/100000),(430243/500000)), ((475909/1000000),(793447/1000000)), ((314641/1000000),(627051/1000000)), ((43969/200000),(15739/31250)), ((172663/500000),(498021/1000000)), ((322121/500000),(790889/1000000)), ((215073/250000),1), ((2537/20000),(182991/500000)), ((27903/200000),(8061/25000)), ((203759/250000),1)]
def cutGroup4 : List Cut := [⟨28,4,false,(430243/500000)⟩, ⟨29,12,true,(27903/200000)⟩, ⟨30,1,true,(27903/200000)⟩, ⟨0,0,true,(4031/31250)⟩, ⟨1,1,true,(34991/250000)⟩, ⟨2,2,true,(141163/250000)⟩, ⟨3,3,true,(479567/1000000)⟩, ⟨4,10,true,(215073/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((4031/31250),(228113/500000)), ((34991/250000),(454327/1000000)), ((141163/250000),(860019/1000000)), ((479567/1000000),(793447/1000000)), ((272127/500000),(430243/500000)), ((475909/1000000),(793447/1000000)), ((314641/1000000),(627051/1000000)), ((43969/200000),(15739/31250)), ((172663/500000),(498021/1000000)), ((322121/500000),(790889/1000000)), ((215073/250000),1), ((129073/1000000),(5516/15625)), ((34991/250000),(8061/25000)), ((164907/200000),1)]
def cutGroup5 : List Cut := [⟨4,11,false,(5516/15625)⟩, ⟨5,0,false,(228113/500000)⟩, ⟨6,12,true,(34991/250000)⟩, ⟨7,11,true,(129073/1000000)⟩, ⟨8,1,false,(454327/1000000)⟩, ⟨9,13,true,(164907/200000)⟩, ⟨10,2,false,(860019/1000000)⟩, ⟨11,4,true,(272127/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4031/31250),(228113/500000)), ((34991/250000),(87987/200000)), ((141163/250000),(860019/1000000)), ((479567/1000000),(793447/1000000)), ((272127/500000),(430243/500000)), ((475909/1000000),(787099/1000000)), ((78667/250000),(155441/250000)), ((43969/200000),(488197/1000000)), ((365569/1000000),(498021/1000000)), ((650597/1000000),(790751/1000000)), ((215073/250000),1), ((129073/1000000),(5516/15625)), ((34991/250000),(8061/25000)), ((164907/200000),1)]
def cutGroup6 : List Cut := [⟨12,5,false,(787099/1000000)⟩, ⟨14,1,false,(87987/200000)⟩, ⟨15,9,true,(650597/1000000)⟩, ⟨16,9,false,(790751/1000000)⟩, ⟨31,6,true,(78667/250000)⟩, ⟨17,6,false,(155441/250000)⟩, ⟨19,7,false,(488197/1000000)⟩, ⟨20,8,true,(365569/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32289/250000),(228113/500000)), ((34991/250000),(87987/200000)), ((141163/250000),(860019/1000000)), ((479567/1000000),(787099/1000000)), ((272127/500000),(860019/1000000)), ((479567/1000000),(787099/1000000)), ((322723/1000000),(155441/250000)), ((222017/1000000),(488197/1000000)), ((365569/1000000),(498021/1000000)), ((650597/1000000),(195733/250000)), ((215073/250000),1), ((129073/1000000),(5516/15625)), ((34991/250000),(159349/500000)), ((164907/200000),1)]
def cutGroup7 : List Cut := [⟨20,9,false,(195733/250000)⟩, ⟨21,7,true,(222017/1000000)⟩, ⟨22,6,true,(322723/1000000)⟩, ⟨23,12,false,(159349/500000)⟩, ⟨24,3,false,(787099/1000000)⟩, ⟨24,5,true,(479567/1000000)⟩, ⟨25,4,false,(860019/1000000)⟩, ⟨26,0,true,(32289/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32413/250000),(228113/500000)), ((8841/62500),(87987/200000)), ((582687/1000000),(858651/1000000)), ((479567/1000000),(787099/1000000)), ((272127/500000),(858651/1000000)), ((479567/1000000),(787099/1000000)), ((322723/1000000),(155441/250000)), ((222017/1000000),(488197/1000000)), ((365569/1000000),(498021/1000000)), ((650597/1000000),(195733/250000)), ((215073/250000),1), ((32289/250000),(5516/15625)), ((141349/1000000),(159349/500000)), ((164907/200000),1)]
def cutGroup8 : List Cut := [⟨32,11,true,(32289/250000)⟩, ⟨27,2,false,(858651/1000000)⟩, ⟨28,4,false,(858651/1000000)⟩, ⟨29,12,true,(141349/1000000)⟩, ⟨30,1,true,(141349/1000000)⟩, ⟨0,0,true,(32413/250000)⟩, ⟨1,1,true,(8841/62500)⟩, ⟨2,2,true,(582687/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32413/250000),(224939/500000)), ((8841/62500),(87987/200000)), ((582687/1000000),(42927/50000)), ((482883/1000000),(787099/1000000)), ((272127/500000),(858651/1000000)), ((479567/1000000),(787099/1000000)), ((322723/1000000),(155441/250000)), ((222017/1000000),(488197/1000000)), ((365569/1000000),(498021/1000000)), ((650597/1000000),(195733/250000)), ((215663/250000),1), ((129671/1000000),(34851/100000)), ((8841/62500),(159349/500000)), ((51623/62500),1)]
def cutGroup9 : List Cut := [⟨3,3,true,(482883/1000000)⟩, ⟨4,10,true,(215663/250000)⟩, ⟨4,11,false,(34851/100000)⟩, ⟨5,0,false,(224939/500000)⟩, ⟨6,12,true,(8841/62500)⟩, ⟨7,11,true,(129671/1000000)⟩, ⟨9,13,true,(51623/62500)⟩, ⟨10,2,false,(42927/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32413/250000),(224939/500000)), ((8841/62500),(434187/1000000)), ((582687/1000000),(42927/50000)), ((482883/1000000),(787099/1000000)), ((548007/1000000),(858651/1000000)), ((479567/1000000),(783859/1000000)), ((20237/62500),(617321/1000000)), ((222017/1000000),(7478/15625)), ((37083/100000),(498021/1000000)), ((326217/500000),(195733/250000)), ((215663/250000),1), ((129671/1000000),(34851/100000)), ((8841/62500),(159349/500000)), ((51623/62500),1)]
def cutGroup10 : List Cut := [⟨11,4,true,(548007/1000000)⟩, ⟨12,5,false,(783859/1000000)⟩, ⟨14,1,false,(434187/1000000)⟩, ⟨15,9,true,(326217/500000)⟩, ⟨31,6,true,(20237/62500)⟩, ⟨17,6,false,(617321/1000000)⟩, ⟨19,7,false,(7478/15625)⟩, ⟨20,8,true,(37083/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((129691/1000000),(224939/500000)), ((8841/62500),(434187/1000000)), ((582687/1000000),(42927/50000)), ((482883/1000000),(783859/1000000)), ((548007/1000000),(42927/50000)), ((482883/1000000),(783859/1000000)), ((324977/1000000),(617321/1000000)), ((111329/500000),(7478/15625)), ((37083/100000),(498021/1000000)), ((326217/500000),(195029/250000)), ((215663/250000),1), ((129671/1000000),(34851/100000)), ((8841/62500),(79157/250000)), ((51623/62500),1)]
def cutGroup11 : List Cut := [⟨20,9,false,(195029/250000)⟩, ⟨21,7,true,(111329/500000)⟩, ⟨22,6,true,(324977/1000000)⟩, ⟨23,12,false,(79157/250000)⟩, ⟨24,3,false,(783859/1000000)⟩, ⟨24,5,true,(482883/1000000)⟩, ⟨25,4,false,(42927/50000)⟩, ⟨26,0,true,(129691/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨32,11,true,(129691/1000000)⟩, ⟨27,2,false,(171567/200000)⟩, ⟨28,4,false,(171567/200000)⟩, ⟨29,12,true,(28433/200000)⟩, ⟨30,1,true,(28433/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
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
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  exact coordinate_bounds p hbox hs hstate102


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((24358632947/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-35606875839/125000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-36226448399/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-56564471769/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-6635176061/31250000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8725714309/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-140369896043/500000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((22767720143/250000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1383745957/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-40634344161/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2587211557/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-25729834647/100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-134223773967/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-51866911067/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-635942377/6250000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-3001546967/100000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((805603021/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((84594663957/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨179, false, (116715453771/500000000000)⟩, ⟨178, false, (59141254129/125000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨149, false, (517117/1000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨139, false, (596495340219/1000000000000)⟩, ⟨138, false, (530186797237/1000000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨134, false, (783859/1000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨129, false, (377419757403/1000000000000)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨245, false, (330930398757/500000000000)⟩, ⟨239, false, (71567/100000)⟩, ⟨235, false, (71567/100000)⟩, ⟨89, false, (870309/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨18, false, (81771/125000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨57, false, (16297020267/100000000000)⟩, ⟨56, false, (267259565931/500000000000)⟩, ⟨45, false, (84594663957/125000000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨28, false, (10886675457/25000000000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨25, false, (305066853/488281250)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (635942377/6250000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3400230123/8000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (54515183317/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨289, true, (369144723389/1000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (40634344161/200000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (140369896043/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (482883/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (847114431/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (27969550133/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (979272577/8000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (116715453771/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((116715453771/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,8) false (59141254129/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 false
              [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10])] ((59141254129/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (64759530131/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((64759530131/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (20502436483/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20502436483/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (147713685087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((147713685087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (517117/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((517117/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (517117/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((517117/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (34215856733/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((34215856733/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (596495340219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((596495340219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (530186797237/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((530186797237/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (247731372549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((247731372549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (171567/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171567/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (783859/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((783859/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (171567/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((171567/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (22241/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((22241/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (377419757403/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((377419757403/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (144393521883/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((144393521883/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (97461529861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((97461529861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (402600472589/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((402600472589/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (783859/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((783859/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (330930398757/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((330930398757/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (71567/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((71567/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (71567/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((71567/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (870309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((870309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (179558199947/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((179558199947/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (81771/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((81771/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (870309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((870309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (16297020267/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((16297020267/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (267259565931/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((267259565931/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (84594663957/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((84594663957/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (787645322963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((787645322963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (171567/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((171567/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (10886675457/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((10886675457/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (45929217243/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((45929217243/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (305066853/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((305066853/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,8) true (635942377/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
              [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-635942377/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3400230123/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3400230123/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (54515183317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-54515183317/500000000000))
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
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (66625335843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-66625335843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (482883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-482883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (28433/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28433/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (369144723389/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-369144723389/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (40634344161/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-40634344161/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (140369896043/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-140369896043/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (482883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-482883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (847114431/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-847114431/2500000000))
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
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (27969550133/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-27969550133/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (979272577/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-979272577/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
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
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 6 8
def clause : Clause := [[(-1,[346, 789]), (1,[468, 379]), (-1,[368, 479]), (-1,[348, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(1,[178]), (-1,[189]), (1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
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
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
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
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(1,[78]), (-1,[89]), (1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 6 3 4 7 9
def clause : Clause := [[(1,[347, 269]), (-1,[479, 236]), (-1,[379, 246]), (-1,[349, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(1,[27, 579]), (-1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (1,[467, 289]), (-1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 2 5 1 7
def clause : Clause := [[(-1,[125, 367]), (-1,[157, 236]), (1,[127, 356]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(1,[347, 579]), (-1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C143

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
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
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 86, 71], ⟨25, true, (308409/1000000)⟩⟩, ⟨.polynomial 1, [72, 70, 46], ⟨125, true, (389171/1000000)⟩⟩, ⟨.polynomial 2, [64, 53, 48], ⟨349, true, (452501/1000000)⟩⟩, ⟨.polynomial 3, [53, 51, 48], ⟨145, true, (29503/100000)⟩⟩, ⟨.polynomial 4, [44, 43, 39], ⟨589, true, (1151/4000)⟩⟩, ⟨.polynomial 5, [99, 93, 98, 96, 39], ⟨13, true, (117147/1000000)⟩⟩, ⟨.polynomial 6, [100, 91, 5, 96, 37], ⟨28, true, (5773/50000)⟩⟩, ⟨.polynomial 7, [98, 88, 97, 94, 33], ⟨36, true, (4401/40000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (4401/40000)⟩, ⟨28, true, (5773/50000)⟩, ⟨13, true, (117147/1000000)⟩, ⟨589, true, (1151/4000)⟩, ⟨145, true, (29503/100000)⟩, ⟨349, true, (452501/1000000)⟩, ⟨125, true, (389171/1000000)⟩, ⟨25, true, (308409/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 90, 92, 91, 31], ⟨15, true, (103973/1000000)⟩⟩, ⟨.polynomial 9, [85, 81, 84, 7, 29], ⟨126, true, (61267/500000)⟩⟩, ⟨.polynomial 10, [74, 66, 71, 70, 22], ⟨358, true, (132939/1000000)⟩⟩, ⟨.polynomial 11, [74, 63, 8, 69, 19], ⟨346, true, (36459/250000)⟩⟩, ⟨.polynomial 12, [74, 68, 73, 69, 24], ⟨378, true, (127957/1000000)⟩⟩, ⟨.polynomial 13, [74, 68, 10, 69, 25], ⟨389, true, (2427/12500)⟩⟩, ⟨.polynomial 14, [74, 66, 73, 72, 22], ⟨356, true, (151701/1000000)⟩⟩, ⟨.polynomial 15, [106, 57, 101, 0, 43], ⟨357, true, (147141/1000000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (147141/1000000)⟩, ⟨356, true, (151701/1000000)⟩, ⟨389, true, (2427/12500)⟩, ⟨378, true, (127957/1000000)⟩, ⟨346, true, (36459/250000)⟩, ⟨358, true, (132939/1000000)⟩, ⟨126, true, (61267/500000)⟩, ⟨15, true, (103973/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [103, 5, 101, 1, 47], ⟨568, true, (41491/250000)⟩⟩, ⟨.polynomial 17, [8, 12, 102, 60, 20], ⟨59, true, (115181/1000000)⟩⟩, ⟨.polynomial 18, [104, 1, 103, 60, 46], ⟨578, true, (149623/1000000)⟩⟩, ⟨.polynomial 19, [112, 66, 101, 95, 34], ⟨14, true, (37547/200000)⟩⟩, ⟨.polynomial 20, [14, 63, 102, 80, 28], ⟨15, true, (63233/500000)⟩⟩, ⟨.polynomial 21, [95, 56, 87, 67, 35], ⟨478, true, (146283/1000000)⟩⟩, ⟨.polynomial 22, [95, 57, 87, 68, 26], ⟨279, true, (83669/500000)⟩⟩, ⟨.polynomial 23, [10, 5, 58, 114, 9, 109, 49], ⟨379, true, (111841/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (111841/1000000)⟩, ⟨279, true, (83669/500000)⟩, ⟨478, true, (146283/1000000)⟩, ⟨15, true, (63233/500000)⟩, ⟨14, true, (37547/200000)⟩, ⟨578, true, (149623/1000000)⟩, ⟨59, true, (115181/1000000)⟩, ⟨568, true, (41491/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 23, 105, 22, 107, 96, 42], ⟨16, true, (56397/500000)⟩⟩, ⟨.polynomial 25, [83, 96, 79, 23, 82, 97, 47], ⟨167, true, (3091/31250)⟩⟩, ⟨.polynomial 26, [84, 96, 78, 24, 81, 98, 48], ⟨169, true, (123083/1000000)⟩⟩, ⟨.polynomial 27, [7, 12, 2, 91, 116, 87, 58], ⟨146, true, (12713/100000)⟩⟩, ⟨.polynomial 28, [115, 83, 69, 22, 10, 86, 39], ⟨69, true, (8833/62500)⟩⟩, ⟨.polynomial 29, [104, 5, 97, 26, 103, 81, 50], ⟨467, true, (13727/125000)⟩⟩, ⟨.polynomial 30, [29, 78, 101, 10, 116, 106, 36], ⟨27, true, (176071/1000000)⟩⟩, ⟨.polynomial 31, [118, 79, 73, 11, 117, 3, 37], ⟨67, true, (53401/500000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (53401/500000)⟩, ⟨27, true, (176071/1000000)⟩, ⟨467, true, (13727/125000)⟩, ⟨69, true, (8833/62500)⟩, ⟨146, true, (12713/100000)⟩, ⟨169, true, (123083/1000000)⟩, ⟨167, true, (3091/31250)⟩, ⟨16, true, (56397/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 10, 115, 82, 117, 80, 35], ⟨47, true, (2767/20000)⟩⟩, ⟨.polynomial 33, [22, 1, 118, 87, 123, 75, 64], ⟨678, true, (51959/500000)⟩⟩, ⟨.polynomial 34, [78, 86, 90, 75, 23, 7, 45], ⟨689, true, (155893/1000000)⟩⟩, ⟨.polynomial 35, [98, 70, 91, 81, 96, 72, 42], ⟨148, true, (5809/20000)⟩⟩, ⟨.polynomial 36, [24, 71, 89, 82, 97, 72, 43], ⟨468, true, (56371/500000)⟩⟩, ⟨.polynomial 37, [97, 72, 93, 76, 26, 74, 40], ⟨379, true, (62707/500000)⟩⟩, ⟨.polynomial 38, [125, 73, 80, 118, 124, 3, 40], ⟨67, true, (22223/200000)⟩⟩, ⟨.polynomial 39, [8, 125, 110], ⟨25, true, (362071/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (362071/1000000)⟩, ⟨67, true, (22223/200000)⟩, ⟨379, true, (62707/500000)⟩, ⟨468, true, (56371/500000)⟩, ⟨148, true, (5809/20000)⟩, ⟨689, true, (155893/1000000)⟩, ⟨678, true, (51959/500000)⟩, ⟨47, true, (2767/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (362071/1000000)⟩, ⟨67, true, (22223/200000)⟩, ⟨379, true, (62707/500000)⟩, ⟨468, true, (56371/500000)⟩, ⟨148, true, (5809/20000)⟩, ⟨689, true, (155893/1000000)⟩, ⟨678, true, (51959/500000)⟩, ⟨47, true, (2767/20000)⟩, ⟨27, true, (176071/1000000)⟩, ⟨467, true, (13727/125000)⟩, ⟨69, true, (8833/62500)⟩, ⟨169, true, (123083/1000000)⟩, ⟨167, true, (3091/31250)⟩, ⟨16, true, (56397/500000)⟩, ⟨279, true, (83669/500000)⟩, ⟨478, true, (146283/1000000)⟩, ⟨15, true, (63233/500000)⟩, ⟨14, true, (37547/200000)⟩, ⟨578, true, (149623/1000000)⟩, ⟨357, true, (147141/1000000)⟩, ⟨356, true, (151701/1000000)⟩, ⟨358, true, (132939/1000000)⟩, ⟨126, true, (61267/500000)⟩, ⟨36, true, (4401/40000)⟩, ⟨28, true, (5773/50000)⟩, ⟨145, true, (29503/100000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨178, false, (59141254129/125000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨149, false, (517117/1000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨139, false, (596495340219/1000000000000)⟩, ⟨138, false, (530186797237/1000000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨245, false, (330930398757/500000000000)⟩, ⟨235, false, (71567/100000)⟩, ⟨89, false, (870309/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨18, false, (81771/125000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨57, false, (16297020267/100000000000)⟩, ⟨56, false, (267259565931/500000000000)⟩, ⟨45, false, (84594663957/125000000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨28, false, (10886675457/25000000000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨25, false, (305066853/488281250)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (54515183317/500000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (482883/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (27969550133/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 29, 30, 32, 33, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 85, 86, 87, 88, 89, 90, 92, 94, 96, 98, 100, 101, 102, 103, 104, 107, 108, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 125, 126, 129, 130, 131, 133, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [23, 1, 71], ⟨37, true, (15707/50000)⟩⟩, ⟨.polynomial 41, [8, 93, 70], ⟨45, true, (17019/50000)⟩⟩, ⟨.polynomial 42, [95, 91, 5], ⟨48, true, (149371/500000)⟩⟩, ⟨.polynomial 43, [95, 4, 65], ⟨56, true, (59423/200000)⟩⟩, ⟨.polynomial 44, [17, 93, 64], ⟨18, true, (149397/500000)⟩⟩, ⟨.polynomial 45, [6, 94, 11], ⟨78, true, (308033/1000000)⟩⟩, ⟨.polynomial 46, [94, 88, 26], ⟨235, true, (337701/1000000)⟩⟩, ⟨.polynomial 47, [88, 21, 68], ⟨259, true, (176669/500000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (176669/500000)⟩, ⟨235, true, (337701/1000000)⟩, ⟨78, true, (308033/1000000)⟩, ⟨18, true, (149397/500000)⟩, ⟨56, true, (59423/200000)⟩, ⟨48, true, (149371/500000)⟩, ⟨45, true, (17019/50000)⟩, ⟨37, true, (15707/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [27, 10, 69], ⟨359, true, (73111/200000)⟩⟩, ⟨.polynomial 49, [82, 80, 21], ⟨137, true, (17807/62500)⟩⟩, ⟨.polynomial 50, [83, 80, 21], ⟨139, true, (309083/1000000)⟩⟩, ⟨.polynomial 51, [20, 76, 70], ⟨469, true, (36977/125000)⟩⟩, ⟨.polynomial 52, [27, 77, 70], ⟨489, true, (332283/1000000)⟩⟩, ⟨.polynomial 53, [77, 75, 25], ⟨156, true, (17807/62500)⟩⟩, ⟨.polynomial 54, [32, 75, 72], ⟨589, true, (335623/1000000)⟩⟩, ⟨.polynomial 55, [42, 41, 73], ⟨189, false, (613561/1000000)⟩⟩]
def state6 : List Endpoint := [⟨189, false, (613561/1000000)⟩, ⟨589, true, (335623/1000000)⟩, ⟨156, true, (17807/62500)⟩, ⟨489, true, (332283/1000000)⟩, ⟨469, true, (36977/125000)⟩, ⟨139, true, (309083/1000000)⟩, ⟨137, true, (17807/62500)⟩, ⟨359, true, (73111/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [11, 51], ⟨13, true, (143939/1000000)⟩⟩, ⟨.polynomial 57, [9, 74], ⟨59, true, (137543/1000000)⟩⟩, ⟨.polynomial 58, [6, 49], ⟨146, true, (146283/1000000)⟩⟩, ⟨.polynomial 59, [91, 55], ⟨378, true, (143873/1000000)⟩⟩, ⟨.polynomial 60, [45], ⟨134, false, (70497/100000)⟩⟩, ⟨.polynomial 61, [95], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [79, 103, 114, 30, 119, 76], ⟨37, false, (588609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [80, 104, 115, 31, 47, 72], ⟨78, false, (297013/500000)⟩⟩]
def state7 : List Endpoint := [⟨78, false, (297013/500000)⟩, ⟨37, false, (588609/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (70497/100000)⟩, ⟨378, true, (143873/1000000)⟩, ⟨146, true, (146283/1000000)⟩, ⟨59, true, (137543/1000000)⟩, ⟨13, true, (143939/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [81, 105, 116, 32, 79, 66], ⟨278, false, (630309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 106, 117, 33, 120, 18], ⟨357, true, (153571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 46, 22, 49, 116, 15, 89], ⟨169, true, (167841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 1, 119, 26, 43, 101], ⟨157, true, (48939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [81, 98, 38, 51, 119, 49, 13], ⟨568, true, (113749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 99, 39, 52, 23, 9, 87], ⟨678, true, (127517/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [82, 99, 122, 37, 120, 96, 93], ⟨179, true, (741/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [82, 93, 32, 123, 122, 2], ⟨578, true, (160329/1000000)⟩⟩]
def state8 : List Endpoint := [⟨578, true, (160329/1000000)⟩, ⟨179, true, (741/6250)⟩, ⟨678, true, (127517/1000000)⟩, ⟨568, true, (113749/500000)⟩, ⟨157, true, (48939/500000)⟩, ⟨169, true, (167841/1000000)⟩, ⟨357, true, (153571/1000000)⟩, ⟨278, false, (630309/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [83, 94, 33, 124, 27, 61, 92], ⟨178, false, (116639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 4, 122, 29, 128, 127], ⟨36, true, (112353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [83, 5, 123, 30, 50, 29], ⟨16, true, (115519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [83, 95, 124, 0, 33, 60, 103], ⟨456, true, (15689/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 6, 125, 37, 133, 123, 122], ⟨236, true, (122119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [81, 1, 119, 121, 120, 29], ⟨269, true, (36791/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 19, 60, 122, 124, 113, 110], ⟨368, true, (115067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [79, 99, 118, 61, 122, 105, 26], ⟨469, true, (341501/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (341501/1000000)⟩, ⟨368, true, (115067/1000000)⟩, ⟨269, true, (36791/250000)⟩, ⟨236, true, (122119/1000000)⟩, ⟨456, true, (15689/100000)⟩, ⟨16, true, (115519/1000000)⟩, ⟨36, true, (112353/1000000)⟩, ⟨178, false, (116639/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨469, true, (341501/1000000)⟩, ⟨368, true, (115067/1000000)⟩, ⟨269, true, (36791/250000)⟩, ⟨236, true, (122119/1000000)⟩, ⟨36, true, (112353/1000000)⟩, ⟨178, false, (116639/250000)⟩, ⟨578, true, (160329/1000000)⟩, ⟨179, true, (741/6250)⟩, ⟨568, true, (113749/500000)⟩, ⟨157, true, (48939/500000)⟩, ⟨169, true, (167841/1000000)⟩, ⟨357, true, (153571/1000000)⟩, ⟨278, false, (630309/1000000)⟩, ⟨78, false, (297013/500000)⟩, ⟨37, false, (588609/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (70497/100000)⟩, ⟨59, true, (137543/1000000)⟩, ⟨13, true, (143939/1000000)⟩, ⟨189, false, (613561/1000000)⟩, ⟨156, true, (17807/62500)⟩, ⟨489, true, (332283/1000000)⟩, ⟨139, true, (309083/1000000)⟩, ⟨137, true, (17807/62500)⟩, ⟨359, true, (73111/200000)⟩, ⟨18, true, (149397/500000)⟩, ⟨56, true, (59423/200000)⟩, ⟨48, true, (149371/500000)⟩, ⟨45, true, (17019/50000)⟩, ⟨25, true, (362071/1000000)⟩, ⟨379, true, (62707/500000)⟩, ⟨148, true, (5809/20000)⟩, ⟨689, true, (155893/1000000)⟩, ⟨47, true, (2767/20000)⟩, ⟨279, true, (83669/500000)⟩, ⟨478, true, (146283/1000000)⟩, ⟨14, true, (37547/200000)⟩, ⟨356, true, (151701/1000000)⟩, ⟨126, true, (61267/500000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨139, false, (596495340219/1000000000000)⟩, ⟨138, false, (530186797237/1000000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨235, false, (71567/100000)⟩, ⟨89, false, (870309/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨57, false, (16297020267/100000000000)⟩, ⟨45, false, (84594663957/125000000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨25, false, (305066853/488281250)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (54515183317/500000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (482883/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (27969550133/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 31, 35, 36, 37, 38, 40, 42, 44, 45, 47, 54, 55, 57, 60, 62, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 129, 130, 131, 132, 133, 134, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [51, 66, 82, 38, 34, 7, 65], ⟨679, true, (26467/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 33, 3, 83, 96, 26, 91], ⟨16, true, (8019/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [50, 22, 78, 39, 98, 31, 97], ⟨26, true, (12217/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [51, 23, 79, 40, 18, 46], ⟨456, false, (390937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [52, 13, 27, 15, 100, 33, 99], ⟨27, true, (91183/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [51, 71, 6, 81, 84, 76, 40], ⟨467, true, (6639/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [51, 16, 80, 82, 83, 30], ⟨356, true, (33039/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 17, 81, 83, 85, 38, 28], ⟨468, true, (161091/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (161091/1000000)⟩, ⟨356, true, (33039/200000)⟩, ⟨467, true, (6639/50000)⟩, ⟨27, true, (91183/500000)⟩, ⟨456, false, (390937/1000000)⟩, ⟨26, true, (12217/100000)⟩, ⟨16, true, (8019/62500)⟩, ⟨679, true, (26467/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 17, 79, 81, 101, 34, 6], ⟨67, true, (2143/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 18, 80, 82, 36, 100, 34], ⟨78, true, (369837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 19, 81, 83, 2, 18, 76], ⟨678, true, (32519/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [53, 76, 81, 46, 47, 36, 101], ⟨17, true, (70151/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 77, 79, 18, 89, 87, 34], ⟨137, true, (69209/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 78, 80, 19, 6, 14, 87], ⟨367, true, (13317/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [54, 79, 81, 20, 34, 80, 24], ⟨167, true, (8693/62500)⟩⟩, ⟨.polynomial 62, [1, 83], ⟨35, true, (353193/500000)⟩⟩]
def state11 : List Endpoint := [⟨35, true, (353193/500000)⟩, ⟨167, true, (8693/62500)⟩, ⟨367, true, (13317/125000)⟩, ⟨137, true, (69209/200000)⟩, ⟨17, true, (70151/500000)⟩, ⟨678, true, (32519/250000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨67, true, (2143/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [84, 5], ⟨58, true, (364963/500000)⟩⟩, ⟨.polynomial 64, [100, 16], ⟨249, true, (352859/500000)⟩⟩, ⟨.polynomial 65, [4, 86], ⟨135, true, (353193/500000)⟩⟩, ⟨.polynomial 0, [14, 111, 103], ⟨25, true, (184183/500000)⟩⟩, ⟨.polynomial 66, [24, 11, 6], ⟨37, true, (356041/1000000)⟩⟩, ⟨.polynomial 67, [114, 110, 13], ⟨48, true, (347091/1000000)⟩⟩, ⟨.polynomial 68, [114, 13, 90], ⟨56, true, (20197/62500)⟩⟩, ⟨.polynomial 69, [81, 0, 112], ⟨568, false, (454157/1000000)⟩⟩]
def state12 : List Endpoint := [⟨568, false, (454157/1000000)⟩, ⟨56, true, (20197/62500)⟩, ⟨48, true, (347091/1000000)⟩, ⟨37, true, (356041/1000000)⟩, ⟨25, true, (184183/500000)⟩, ⟨135, true, (353193/500000)⟩, ⟨249, true, (352859/500000)⟩, ⟨58, true, (364963/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [22, 113, 90], ⟨18, true, (4911/15625)⟩⟩, ⟨.polynomial 71, [28, 110, 18], ⟨235, true, (190157/500000)⟩⟩, ⟨.polynomial 72, [29, 109, 12], ⟨237, true, (64331/200000)⟩⟩, ⟨.polynomial 73, [113, 110, 21], ⟨247, true, (15939/50000)⟩⟩, ⟨.polynomial 74, [111, 110, 17], ⟨278, true, (79019/250000)⟩⟩, ⟨.polynomial 75, [111, 31, 61], ⟨289, true, (396057/1000000)⟩⟩, ⟨.polynomial 76, [41, 60, 97], ⟨359, true, (74397/200000)⟩⟩, ⟨.polynomial 77, [107, 32, 97], ⟨138, true, (301067/1000000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (301067/1000000)⟩, ⟨359, true, (74397/200000)⟩, ⟨289, true, (396057/1000000)⟩, ⟨278, true, (79019/250000)⟩, ⟨247, true, (15939/50000)⟩, ⟨237, true, (64331/200000)⟩, ⟨235, true, (190157/500000)⟩, ⟨18, true, (4911/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨138, true, (301067/1000000)⟩, ⟨359, true, (74397/200000)⟩, ⟨289, true, (396057/1000000)⟩, ⟨278, true, (79019/250000)⟩, ⟨247, true, (15939/50000)⟩, ⟨237, true, (64331/200000)⟩, ⟨235, true, (190157/500000)⟩, ⟨18, true, (4911/15625)⟩, ⟨568, false, (454157/1000000)⟩, ⟨56, true, (20197/62500)⟩, ⟨48, true, (347091/1000000)⟩, ⟨37, true, (356041/1000000)⟩, ⟨25, true, (184183/500000)⟩, ⟨135, true, (353193/500000)⟩, ⟨249, true, (352859/500000)⟩, ⟨58, true, (364963/500000)⟩, ⟨35, true, (353193/500000)⟩, ⟨167, true, (8693/62500)⟩, ⟨367, true, (13317/125000)⟩, ⟨137, true, (69209/200000)⟩, ⟨17, true, (70151/500000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨27, true, (91183/500000)⟩, ⟨456, false, (390937/1000000)⟩, ⟨26, true, (12217/100000)⟩, ⟨679, true, (26467/250000)⟩, ⟨469, true, (341501/1000000)⟩, ⟨368, true, (115067/1000000)⟩, ⟨236, true, (122119/1000000)⟩, ⟨178, false, (116639/250000)⟩, ⟨179, true, (741/6250)⟩, ⟨157, true, (48939/500000)⟩, ⟨169, true, (167841/1000000)⟩, ⟨357, true, (153571/1000000)⟩, ⟨278, false, (630309/1000000)⟩, ⟨78, false, (297013/500000)⟩, ⟨37, false, (588609/1000000)⟩, ⟨134, false, (70497/100000)⟩, ⟨59, true, (137543/1000000)⟩, ⟨13, true, (143939/1000000)⟩, ⟨189, false, (613561/1000000)⟩, ⟨45, true, (17019/50000)⟩, ⟨148, true, (5809/20000)⟩, ⟨47, true, (2767/20000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨139, false, (596495340219/1000000000000)⟩, ⟨138, false, (530186797237/1000000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨235, false, (71567/100000)⟩, ⟨89, false, (870309/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨57, false, (16297020267/100000000000)⟩, ⟨45, false, (84594663957/125000000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨25, false, (305066853/488281250)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (482883/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (27969550133/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 27, 28, 29, 31, 32, 33, 35, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 60, 63, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [79, 78, 32], ⟨139, true, (353841/1000000)⟩⟩, ⟨.polynomial 79, [77, 76, 31], ⟨149, true, (3807/12500)⟩⟩, ⟨.polynomial 80, [33, 75, 19], ⟨156, true, (164983/500000)⟩⟩, ⟨.polynomial 81, [76, 75, 28], ⟨569, true, (72967/250000)⟩⟩, ⟨.polynomial 8, [19, 95, 42, 11, 65], ⟨15, true, (127671/1000000)⟩⟩, ⟨.polynomial 10, [88, 5, 85, 18, 42], ⟨358, true, (1539/10000)⟩⟩, ⟨.polynomial 12, [87, 6, 86, 25, 43], ⟨378, true, (159463/1000000)⟩⟩, ⟨.polynomial 82, [20, 25, 40, 86, 59], ⟨356, true, (36143/200000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (36143/200000)⟩, ⟨378, true, (159463/1000000)⟩, ⟨358, true, (1539/10000)⟩, ⟨15, true, (127671/1000000)⟩, ⟨569, true, (72967/250000)⟩, ⟨156, true, (164983/500000)⟩, ⟨149, true, (3807/12500)⟩, ⟨139, true, (353841/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 83, [24, 93, 100, 14, 77], ⟨357, true, (80879/500000)⟩⟩, ⟨.polynomial 84, [4, 0, 101, 22, 76], ⟨157, true, (20131/200000)⟩⟩, ⟨.polynomial 20, [49, 84, 101, 23, 60], ⟨15, true, (66287/500000)⟩⟩, ⟨.polynomial 85, [18, 9, 102, 53, 51], ⟨14, true, (200039/1000000)⟩⟩, ⟨.polynomial 86, [21, 39, 102, 4, 20], ⟨36, true, (743/6250)⟩⟩, ⟨.polynomial 87, [22, 84, 103, 10, 21], ⟨16, true, (66871/500000)⟩⟩, ⟨.polynomial 88, [101, 10, 100, 40, 37], ⟨269, true, (9417/62500)⟩⟩, ⟨.polynomial 89, [26, 100, 107, 20, 83], ⟨357, true, (171529/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (171529/1000000)⟩, ⟨269, true, (9417/62500)⟩, ⟨16, true, (66871/500000)⟩, ⟨36, true, (743/6250)⟩, ⟨14, true, (200039/1000000)⟩, ⟨15, true, (66287/500000)⟩, ⟨157, true, (20131/200000)⟩, ⟨357, true, (80879/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 90, [59, 101, 108, 20, 84], ⟨457, true, (57851/500000)⟩⟩, ⟨.polynomial 91, [39, 93, 37, 21, 74], ⟨47, true, (15823/100000)⟩⟩, ⟨.polynomial 21, [22, 88, 21, 93, 73], ⟨478, true, (82957/500000)⟩⟩, ⟨.polynomial 22, [33, 89, 21, 94, 66], ⟨279, true, (86709/500000)⟩⟩, ⟨.polynomial 92, [94, 7, 19, 29, 21, 6, 73], ⟨69, true, (204177/1000000)⟩⟩, ⟨.polynomial 93, [95, 115, 20, 36, 22, 28, 74], ⟨89, true, (224751/500000)⟩⟩, ⟨.polynomial 94, [35, 46, 11, 50, 61, 108, 89], ⟨126, true, (67539/500000)⟩⟩, ⟨.polynomial 95, [32, 16, 113, 7, 38, 41, 59], ⟨568, true, (123381/500000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (123381/500000)⟩, ⟨126, true, (67539/500000)⟩, ⟨89, true, (224751/500000)⟩, ⟨69, true, (204177/1000000)⟩, ⟨279, true, (86709/500000)⟩, ⟨478, true, (82957/500000)⟩, ⟨47, true, (15823/100000)⟩, ⟨457, true, (57851/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [36, 100, 109, 12, 116, 112, 72], ⟨27, true, (189067/1000000)⟩⟩, ⟨.polynomial 96, [66, 96, 102, 11, 35, 22, 88], ⟨146, true, (91129/500000)⟩⟩, ⟨.polynomial 97, [122, 2, 32, 116, 38, 53, 93], ⟨268, true, (58697/500000)⟩⟩, ⟨.polynomial 98, [69, 105, 27, 53, 107, 59, 64], ⟨689, true, (2063/10000)⟩⟩, ⟨.polynomial 35, [110, 98, 28, 103, 108, 58, 77], ⟨148, true, (38329/125000)⟩⟩, ⟨.polynomial 37, [42, 99, 29, 101, 23, 59, 75], ⟨379, true, (27299/200000)⟩⟩, ⟨.polynomial 38, [39, 100, 103, 8, 122, 2, 75], ⟨67, true, (28117/200000)⟩⟩, ⟨.polynomial 39, [6, 123, 116], ⟨25, true, (375067/1000000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (375067/1000000)⟩, ⟨67, true, (28117/200000)⟩, ⟨379, true, (27299/200000)⟩, ⟨148, true, (38329/125000)⟩, ⟨689, true, (2063/10000)⟩, ⟨268, true, (58697/500000)⟩, ⟨146, true, (91129/500000)⟩, ⟨27, true, (189067/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨25, true, (375067/1000000)⟩, ⟨67, true, (28117/200000)⟩, ⟨379, true, (27299/200000)⟩, ⟨148, true, (38329/125000)⟩, ⟨689, true, (2063/10000)⟩, ⟨268, true, (58697/500000)⟩, ⟨146, true, (91129/500000)⟩, ⟨27, true, (189067/1000000)⟩, ⟨568, true, (123381/500000)⟩, ⟨126, true, (67539/500000)⟩, ⟨69, true, (204177/1000000)⟩, ⟨279, true, (86709/500000)⟩, ⟨478, true, (82957/500000)⟩, ⟨47, true, (15823/100000)⟩, ⟨457, true, (57851/500000)⟩, ⟨357, true, (171529/1000000)⟩, ⟨269, true, (9417/62500)⟩, ⟨16, true, (66871/500000)⟩, ⟨36, true, (743/6250)⟩, ⟨14, true, (200039/1000000)⟩, ⟨15, true, (66287/500000)⟩, ⟨157, true, (20131/200000)⟩, ⟨356, true, (36143/200000)⟩, ⟨378, true, (159463/1000000)⟩, ⟨358, true, (1539/10000)⟩, ⟨569, true, (72967/250000)⟩, ⟨149, true, (3807/12500)⟩, ⟨139, true, (353841/1000000)⟩, ⟨138, true, (301067/1000000)⟩, ⟨237, true, (64331/200000)⟩, ⟨48, true, (347091/1000000)⟩, ⟨135, true, (353193/500000)⟩, ⟨249, true, (352859/500000)⟩, ⟨58, true, (364963/500000)⟩, ⟨167, true, (8693/62500)⟩, ⟨367, true, (13317/125000)⟩, ⟨137, true, (69209/200000)⟩, ⟨17, true, (70151/500000)⟩, ⟨78, true, (369837/1000000)⟩, ⟨178, false, (116639/250000)⟩, ⟨278, false, (630309/1000000)⟩, ⟨78, false, (297013/500000)⟩, ⟨37, false, (588609/1000000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨138, false, (530186797237/1000000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨235, false, (71567/100000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨57, false, (16297020267/100000000000)⟩, ⟨45, false, (84594663957/125000000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨25, false, (305066853/488281250)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (27969550133/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 37, 42, 45, 46, 47, 49, 50, 51, 52, 53, 61, 66, 67, 68, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [18, 1, 35], ⟨37, true, (366001/1000000)⟩⟩, ⟨.polynomial 41, [14, 89, 15], ⟨45, true, (91733/250000)⟩⟩, ⟨.polynomial 43, [90, 3, 72], ⟨56, true, (65317/200000)⟩⟩, ⟨.polynomial 99, [63, 89, 11], ⟨56, false, (530547/1000000)⟩⟩, ⟨.polynomial 44, [21, 90, 72], ⟨18, true, (159871/500000)⟩⟩, ⟨.polynomial 100, [91, 15, 9], ⟨89, true, (503477/1000000)⟩⟩, ⟨.polynomial 101, [47, 65, 73], ⟨89, false, (860143/1000000)⟩⟩, ⟨.polynomial 102, [90, 12, 15], ⟨258, true, (114289/250000)⟩⟩]
def state18 : List Endpoint := [⟨258, true, (114289/250000)⟩, ⟨89, false, (860143/1000000)⟩, ⟨89, true, (503477/1000000)⟩, ⟨18, true, (159871/500000)⟩, ⟨56, false, (530547/1000000)⟩, ⟨56, true, (65317/200000)⟩, ⟨45, true, (91733/250000)⟩, ⟨37, true, (366001/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 103, [13, 24, 12], ⟨289, true, (237183/500000)⟩⟩, ⟨.polynomial 48, [24, 11, 78], ⟨359, true, (6266/15625)⟩⟩, ⟨.polynomial 104, [60, 12, 53], ⟨139, false, (592399/1000000)⟩⟩, ⟨.polynomial 105, [25, 84, 32], ⟨145, true, (309357/1000000)⟩⟩, ⟨.polynomial 52, [24, 84, 79], ⟨489, true, (175957/500000)⟩⟩, ⟨.polynomial 53, [34, 83, 47], ⟨156, true, (332743/1000000)⟩⟩, ⟨.polynomial 55, [53, 57, 81], ⟨189, false, (606987/1000000)⟩⟩, ⟨.polynomial 56, [10, 64], ⟨13, true, (15403/100000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (15403/100000)⟩, ⟨189, false, (606987/1000000)⟩, ⟨156, true, (332743/1000000)⟩, ⟨489, true, (175957/500000)⟩, ⟨145, true, (309357/1000000)⟩, ⟨139, false, (592399/1000000)⟩, ⟨359, true, (6266/15625)⟩, ⟨289, true, (237183/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 106, [41, 12], ⟨59, true, (140499/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨134, false, (690643/1000000)⟩⟩, ⟨.polynomial 61, [49], ⟨345, false, (146807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [85, 101, 107, 26, 52, 11], ⟨578, true, (1767/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 42, 17, 38, 107, 47, 91], ⟨169, true, (12019/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [85, 36, 109, 20, 111, 81], ⟨78, false, (117961/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 37, 110, 21, 42, 53], ⟨157, true, (103089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 58, 24, 41, 56, 47, 3], ⟨568, true, (262763/1000000)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (262763/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨78, false, (117961/200000)⟩, ⟨169, true, (12019/62500)⟩, ⟨578, true, (1767/10000)⟩, ⟨345, false, (146807/500000)⟩, ⟨134, false, (690643/1000000)⟩, ⟨59, true, (140499/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 99, 34, 42, 62, 47, 91], ⟨678, true, (28583/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 39, 113, 38, 112, 51, 96], ⟨179, true, (15259/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [22, 96, 27, 114, 21, 71, 94], ⟨178, false, (460237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 2, 113, 28, 119, 56, 112], ⟨236, true, (64527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 34, 37, 112, 113, 105, 56], ⟨368, true, (23537/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 97, 34, 38, 61, 55, 16], ⟨469, true, (182547/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [84, 98, 35, 39, 41, 4, 97], ⟨679, true, (54043/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [71, 6, 36, 112, 122, 68, 26], ⟨16, true, (4227/31250)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (4227/31250)⟩, ⟨679, true, (54043/500000)⟩, ⟨469, true, (182547/500000)⟩, ⟨368, true, (23537/200000)⟩, ⟨236, true, (64527/500000)⟩, ⟨178, false, (460237/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨678, true, (28583/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [83, 18, 108, 54, 13, 79], ⟨456, false, (187181/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [84, 10, 69, 48, 125, 33, 124], ⟨27, true, (206783/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [84, 68, 69, 110, 98, 54, 95], ⟨56, false, (257223/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [85, 69, 70, 111, 66, 50], ⟨356, true, (36817/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [85, 104, 7, 112, 114, 109, 48], ⟨467, true, (136223/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [26, 16, 112, 113, 114, 40, 24], ⟨468, true, (10449/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 15, 111, 52, 127, 35, 6], ⟨67, true, (28893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [86, 16, 112, 53, 69, 72, 34], ⟨78, true, (199481/500000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (199481/500000)⟩, ⟨67, true, (28893/200000)⟩, ⟨468, true, (10449/62500)⟩, ⟨467, true, (136223/1000000)⟩, ⟨356, true, (36817/200000)⟩, ⟨56, false, (257223/500000)⟩, ⟨27, true, (206783/1000000)⟩, ⟨456, false, (187181/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨78, true, (199481/500000)⟩, ⟨67, true, (28893/200000)⟩, ⟨468, true, (10449/62500)⟩, ⟨467, true, (136223/1000000)⟩, ⟨356, true, (36817/200000)⟩, ⟨56, false, (257223/500000)⟩, ⟨27, true, (206783/1000000)⟩, ⟨456, false, (187181/500000)⟩, ⟨16, true, (4227/31250)⟩, ⟨679, true, (54043/500000)⟩, ⟨469, true, (182547/500000)⟩, ⟨368, true, (23537/200000)⟩, ⟨236, true, (64527/500000)⟩, ⟨178, false, (460237/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨678, true, (28583/200000)⟩, ⟨568, true, (262763/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨169, true, (12019/62500)⟩, ⟨578, true, (1767/10000)⟩, ⟨134, false, (690643/1000000)⟩, ⟨59, true, (140499/1000000)⟩, ⟨13, true, (15403/100000)⟩, ⟨189, false, (606987/1000000)⟩, ⟨156, true, (332743/1000000)⟩, ⟨139, false, (592399/1000000)⟩, ⟨359, true, (6266/15625)⟩, ⟨289, true, (237183/500000)⟩, ⟨89, false, (860143/1000000)⟩, ⟨89, true, (503477/1000000)⟩, ⟨18, true, (159871/500000)⟩, ⟨45, true, (91733/250000)⟩, ⟨148, true, (38329/125000)⟩, ⟨268, true, (58697/500000)⟩, ⟨478, true, (82957/500000)⟩, ⟨47, true, (15823/100000)⟩, ⟨357, true, (171529/1000000)⟩, ⟨36, true, (743/6250)⟩, ⟨14, true, (200039/1000000)⟩, ⟨358, true, (1539/10000)⟩, ⟨139, true, (353841/1000000)⟩, ⟨138, true, (301067/1000000)⟩, ⟨135, true, (353193/500000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨235, false, (71567/100000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨345, true, (28433/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 38, 43, 45, 52, 53, 55, 58, 59, 64, 67, 68, 71, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [46, 63, 68, 34, 38, 30, 83], ⟨17, true, (2274/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 64, 66, 20, 43, 42, 41], ⟨137, true, (373673/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 65, 67, 21, 6, 13, 73], ⟨367, true, (877/8000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [47, 66, 68, 22, 27, 67, 21], ⟨167, true, (38631/250000)⟩⟩, ⟨.polynomial 62, [1, 70], ⟨35, true, (28379/40000)⟩⟩, ⟨.polynomial 63, [71, 20], ⟨58, true, (148553/200000)⟩⟩, ⟨.polynomial 64, [83, 15], ⟨249, true, (22123/31250)⟩⟩, ⟨.polynomial 65, [4, 73], ⟨135, true, (28379/40000)⟩⟩]
def state23 : List Endpoint := [⟨135, true, (28379/40000)⟩, ⟨249, true, (22123/31250)⟩, ⟨58, true, (148553/200000)⟩, ⟨35, true, (28379/40000)⟩, ⟨167, true, (38631/250000)⟩, ⟨367, true, (877/8000)⟩, ⟨137, true, (373673/1000000)⟩, ⟨17, true, (2274/15625)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [14, 92, 86], ⟨25, true, (392783/1000000)⟩⟩, ⟨.polynomial 66, [46, 10, 6], ⟨37, true, (37297/100000)⟩⟩, ⟨.polynomial 67, [95, 92, 12], ⟨48, true, (11037/31250)⟩⟩, ⟨.polynomial 68, [95, 12, 77], ⟨56, true, (66093/200000)⟩⟩, ⟨.polynomial 69, [71, 0, 94], ⟨568, false, (111711/250000)⟩⟩, ⟨.polynomial 70, [21, 95, 77], ⟨18, true, (20079/62500)⟩⟩, ⟨.polynomial 71, [26, 93, 18], ⟨235, true, (406139/1000000)⟩⟩, ⟨.polynomial 72, [27, 92, 12], ⟨237, true, (331679/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (331679/1000000)⟩, ⟨235, true, (406139/1000000)⟩, ⟨18, true, (20079/62500)⟩, ⟨568, false, (111711/250000)⟩, ⟨56, true, (66093/200000)⟩, ⟨48, true, (11037/31250)⟩, ⟨37, true, (37297/100000)⟩, ⟨25, true, (392783/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [96, 93, 19], ⟨247, true, (322223/1000000)⟩⟩, ⟨.polynomial 74, [94, 50, 32], ⟨278, true, (353309/1000000)⟩⟩, ⟨.polynomial 77, [90, 29, 82], ⟨138, true, (60737/200000)⟩⟩, ⟨.polynomial 78, [91, 90, 37], ⟨139, true, (5911/15625)⟩⟩, ⟨.polynomial 79, [89, 88, 34], ⟨149, true, (38509/125000)⟩⟩, ⟨.polynomial 80, [38, 87, 17], ⟨156, true, (350613/1000000)⟩⟩, ⟨.polynomial 81, [88, 87, 31], ⟨569, true, (147043/500000)⟩⟩, ⟨.polynomial 8, [17, 106, 44, 9, 51], ⟨15, true, (26557/200000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (26557/200000)⟩, ⟨569, true, (147043/500000)⟩, ⟨156, true, (350613/1000000)⟩, ⟨149, true, (38509/125000)⟩, ⟨139, true, (5911/15625)⟩, ⟨138, true, (60737/200000)⟩, ⟨278, true, (353309/1000000)⟩, ⟨247, true, (322223/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 107, [111, 63, 19, 105, 81], ⟨38, true, (112193/1000000)⟩⟩, ⟨.polynomial 10, [101, 6, 98, 17, 45], ⟨358, true, (158047/1000000)⟩⟩, ⟨.polynomial 12, [100, 7, 99, 24, 46], ⟨378, true, (167501/1000000)⟩⟩, ⟨.polynomial 82, [19, 24, 63, 99, 76], ⟨356, true, (189173/1000000)⟩⟩, ⟨.polynomial 108, [23, 98, 59, 2, 87], ⟨345, true, (142447/1000000)⟩⟩, ⟨.polynomial 84, [5, 65, 113, 21, 90], ⟨157, true, (103467/1000000)⟩⟩, ⟨.polynomial 20, [52, 97, 113, 22, 55], ⟨15, true, (3389/25000)⟩⟩, ⟨.polynomial 85, [17, 10, 114, 63, 54], ⟨14, true, (52509/250000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (52509/250000)⟩, ⟨15, true, (3389/25000)⟩, ⟨157, true, (103467/1000000)⟩, ⟨345, true, (142447/1000000)⟩, ⟨356, true, (189173/1000000)⟩, ⟨378, true, (167501/1000000)⟩, ⟨358, true, (158047/1000000)⟩, ⟨38, true, (112193/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [20, 43, 114, 4, 19], ⟨36, true, (63203/500000)⟩⟩, ⟨.polynomial 87, [21, 97, 115, 11, 20], ⟨16, true, (567/4000)⟩⟩, ⟨.polynomial 88, [114, 11, 113, 44, 41], ⟨269, true, (32751/200000)⟩⟩, ⟨.polynomial 89, [25, 113, 119, 19, 97], ⟨357, true, (178351/1000000)⟩⟩, ⟨.polynomial 90, [71, 114, 120, 19, 98], ⟨457, true, (24321/200000)⟩⟩, ⟨.polynomial 91, [43, 106, 36, 20, 91], ⟨47, true, (8481/50000)⟩⟩, ⟨.polynomial 109, [122, 20, 38, 116, 100], ⟨578, true, (47601/250000)⟩⟩, ⟨.polynomial 21, [22, 102, 21, 107, 91], ⟨478, true, (5517/31250)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (5517/31250)⟩, ⟨578, true, (47601/250000)⟩, ⟨47, true, (8481/50000)⟩, ⟨457, true, (24321/200000)⟩, ⟨357, true, (178351/1000000)⟩, ⟨269, true, (32751/200000)⟩, ⟨16, true, (567/4000)⟩, ⟨36, true, (63203/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨478, true, (5517/31250)⟩, ⟨578, true, (47601/250000)⟩, ⟨47, true, (8481/50000)⟩, ⟨457, true, (24321/200000)⟩, ⟨357, true, (178351/1000000)⟩, ⟨269, true, (32751/200000)⟩, ⟨16, true, (567/4000)⟩, ⟨36, true, (63203/500000)⟩, ⟨14, true, (52509/250000)⟩, ⟨15, true, (3389/25000)⟩, ⟨157, true, (103467/1000000)⟩, ⟨345, true, (142447/1000000)⟩, ⟨356, true, (189173/1000000)⟩, ⟨378, true, (167501/1000000)⟩, ⟨358, true, (158047/1000000)⟩, ⟨38, true, (112193/1000000)⟩, ⟨156, true, (350613/1000000)⟩, ⟨149, true, (38509/125000)⟩, ⟨139, true, (5911/15625)⟩, ⟨138, true, (60737/200000)⟩, ⟨247, true, (322223/1000000)⟩, ⟨237, true, (331679/1000000)⟩, ⟨235, true, (406139/1000000)⟩, ⟨56, true, (66093/200000)⟩, ⟨48, true, (11037/31250)⟩, ⟨25, true, (392783/1000000)⟩, ⟨135, true, (28379/40000)⟩, ⟨249, true, (22123/31250)⟩, ⟨58, true, (148553/200000)⟩, ⟨167, true, (38631/250000)⟩, ⟨367, true, (877/8000)⟩, ⟨137, true, (373673/1000000)⟩, ⟨78, true, (199481/500000)⟩, ⟨56, false, (257223/500000)⟩, ⟨469, true, (182547/500000)⟩, ⟨368, true, (23537/200000)⟩, ⟨178, false, (460237/1000000)⟩, ⟨179, true, (15259/125000)⟩, ⟨568, true, (262763/1000000)⟩, ⟨169, true, (12019/62500)⟩, ⟨134, false, (690643/1000000)⟩, ⟨359, true, (6266/15625)⟩, ⟨289, true, (237183/500000)⟩, ⟨89, true, (503477/1000000)⟩, ⟨45, true, (91733/250000)⟩, ⟨148, true, (38329/125000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨135, false, (171567/200000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 28, 29, 31, 32, 33, 34, 36, 37, 38, 40, 45, 50, 51, 53, 54, 56, 58, 60, 66, 67, 69, 71, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [27, 65, 42, 70, 49], ⟨279, true, (186093/1000000)⟩⟩, ⟨.polynomial 92, [70, 8, 19, 24, 42, 7, 54], ⟨69, true, (28213/125000)⟩⟩, ⟨.polynomial 110, [90, 18, 24, 8, 27, 76, 65], ⟨126, true, (18463/125000)⟩⟩, ⟨.polynomial 96, [47, 69, 75, 9, 27, 19, 64], ⟨146, true, (1229/6250)⟩⟩, ⟨.polynomial 97, [92, 42, 26, 87, 29, 39, 67], ⟨268, true, (63201/500000)⟩⟩, ⟨.polynomial 98, [50, 78, 24, 39, 80, 44, 45], ⟨689, true, (113861/500000)⟩⟩, ⟨.polynomial 111, [15, 71, 75, 38, 90, 7, 42], ⟨59, true, (29297/200000)⟩⟩, ⟨.polynomial 35, [84, 72, 26, 77, 82, 44, 58], ⟨148, true, (154357/500000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (154357/500000)⟩, ⟨59, true, (29297/200000)⟩, ⟨689, true, (113861/500000)⟩, ⟨268, true, (63201/500000)⟩, ⟨146, true, (1229/6250)⟩, ⟨126, true, (18463/125000)⟩, ⟨69, true, (28213/125000)⟩, ⟨279, true, (186093/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [34, 73, 27, 75, 22, 45, 56], ⟨379, true, (69209/500000)⟩⟩, ⟨.polynomial 38, [32, 74, 77, 52, 94, 3, 56], ⟨67, true, (152463/1000000)⟩⟩, ⟨.polynomial 112, [73, 95, 14], ⟨37, false, (146621/250000)⟩⟩, ⟨.polynomial 40, [18, 1, 41], ⟨37, true, (194247/500000)⟩⟩, ⟨.polynomial 41, [14, 97, 15], ⟨45, true, (15369/40000)⟩⟩, ⟨.polynomial 43, [98, 3, 81], ⟨56, true, (338463/1000000)⟩⟩, ⟨.polynomial 99, [0, 75, 97], ⟨568, false, (219423/500000)⟩⟩, ⟨.polynomial 113, [100, 76, 16], ⟨78, false, (117381/200000)⟩⟩]
def state29 : List Endpoint := [⟨78, false, (117381/200000)⟩, ⟨568, false, (219423/500000)⟩, ⟨56, true, (338463/1000000)⟩, ⟨45, true, (15369/40000)⟩, ⟨37, true, (194247/500000)⟩, ⟨37, false, (146621/250000)⟩, ⟨67, true, (152463/1000000)⟩, ⟨379, true, (69209/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [22, 99, 82], ⟨18, true, (1311/4000)⟩⟩, ⟨.polynomial 100, [100, 15, 11], ⟨89, true, (273213/500000)⟩⟩, ⟨.polynomial 101, [2, 78, 83], ⟨89, false, (426511/500000)⟩⟩, ⟨.polynomial 103, [14, 24, 13], ⟨289, true, (517879/1000000)⟩⟩, ⟨.polynomial 48, [24, 11, 87], ⟨359, true, (409769/1000000)⟩⟩, ⟨.polynomial 104, [73, 12, 67], ⟨139, false, (147619/250000)⟩⟩, ⟨.polynomial 105, [25, 93, 32], ⟨145, true, (39759/125000)⟩⟩, ⟨.polynomial 52, [23, 93, 88], ⟨489, true, (22659/62500)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (22659/62500)⟩, ⟨145, true, (39759/125000)⟩, ⟨139, false, (147619/250000)⟩, ⟨359, true, (409769/1000000)⟩, ⟨289, true, (517879/1000000)⟩, ⟨89, false, (426511/500000)⟩, ⟨89, true, (273213/500000)⟩, ⟨18, true, (1311/4000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [34, 92, 53], ⟨156, true, (350991/1000000)⟩⟩, ⟨.polynomial 55, [61, 71, 90], ⟨189, false, (150167/250000)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (85241/125000)⟩⟩, ⟨.polynomial 61, [38], ⟨135, false, (857553/1000000)⟩⟩, ⟨.polynomial 61, [54], ⟨345, false, (11621/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 41, 15, 36, 113, 47, 98], ⟨169, true, (3212/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [93, 34, 115, 18, 45, 91], ⟨78, false, (11657/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [94, 35, 116, 19, 40, 57], ⟨157, true, (105099/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (105099/1000000)⟩, ⟨78, false, (11657/20000)⟩, ⟨169, true, (3212/15625)⟩, ⟨345, false, (11621/40000)⟩, ⟨135, false, (857553/1000000)⟩, ⟨134, false, (85241/125000)⟩, ⟨189, false, (150167/250000)⟩, ⟨156, true, (350991/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 36, 117, 20, 116, 50, 101], ⟨179, true, (12393/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 63, 23, 40, 61, 47, 34], ⟨568, true, (54863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [96, 107, 32, 41, 66, 47, 99], ⟨678, true, (75237/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [68, 103, 25, 120, 18, 83, 101], ⟨178, false, (447527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [97, 2, 119, 22, 97], ⟨56, false, (251497/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [98, 3, 120, 23, 46, 20], ⟨16, true, (141947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [99, 4, 121, 24, 31, 20], ⟨69, true, (114079/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 4, 122, 29, 127, 60, 121], ⟨236, true, (131083/1000000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (131083/1000000)⟩, ⟨69, true, (114079/500000)⟩, ⟨16, true, (141947/1000000)⟩, ⟨56, false, (251497/500000)⟩, ⟨178, false, (447527/1000000)⟩, ⟨678, true, (75237/500000)⟩, ⟨568, true, (54863/200000)⟩, ⟨179, true, (12393/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (131083/1000000)⟩, ⟨69, true, (114079/500000)⟩, ⟨16, true, (141947/1000000)⟩, ⟨56, false, (251497/500000)⟩, ⟨178, false, (447527/1000000)⟩, ⟨678, true, (75237/500000)⟩, ⟨568, true, (54863/200000)⟩, ⟨179, true, (12393/100000)⟩, ⟨157, true, (105099/1000000)⟩, ⟨169, true, (3212/15625)⟩, ⟨345, false, (11621/40000)⟩, ⟨135, false, (857553/1000000)⟩, ⟨134, false, (85241/125000)⟩, ⟨189, false, (150167/250000)⟩, ⟨156, true, (350991/1000000)⟩, ⟨489, true, (22659/62500)⟩, ⟨139, false, (147619/250000)⟩, ⟨359, true, (409769/1000000)⟩, ⟨289, true, (517879/1000000)⟩, ⟨89, false, (426511/500000)⟩, ⟨18, true, (1311/4000)⟩, ⟨568, false, (219423/500000)⟩, ⟨56, true, (338463/1000000)⟩, ⟨45, true, (15369/40000)⟩, ⟨37, false, (146621/250000)⟩, ⟨67, true, (152463/1000000)⟩, ⟨148, true, (154357/500000)⟩, ⟨59, true, (29297/200000)⟩, ⟨689, true, (113861/500000)⟩, ⟨268, true, (63201/500000)⟩, ⟨146, true, (1229/6250)⟩, ⟨126, true, (18463/125000)⟩, ⟨279, true, (186093/1000000)⟩, ⟨478, true, (5517/31250)⟩, ⟨578, true, (47601/250000)⟩, ⟨47, true, (8481/50000)⟩, ⟨457, true, (24321/200000)⟩, ⟨357, true, (178351/1000000)⟩, ⟨36, true, (63203/500000)⟩, ⟨14, true, (52509/250000)⟩, ⟨345, true, (142447/1000000)⟩, ⟨356, true, (189173/1000000)⟩, ⟨38, true, (112193/1000000)⟩, ⟨149, true, (38509/125000)⟩, ⟨139, true, (5911/15625)⟩, ⟨138, true, (60737/200000)⟩, ⟨247, true, (322223/1000000)⟩, ⟨48, true, (11037/31250)⟩, ⟨25, true, (392783/1000000)⟩, ⟨135, true, (28379/40000)⟩, ⟨249, true, (22123/31250)⟩, ⟨58, true, (148553/200000)⟩, ⟨167, true, (38631/250000)⟩, ⟨367, true, (877/8000)⟩, ⟨137, true, (373673/1000000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 47, 48, 51, 52, 55, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 30, 31, 89, 90, 83, 45], ⟨368, true, (29499/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 75, 30, 32, 47, 80, 34], ⟨467, true, (139619/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [66, 76, 31, 33, 52, 45, 17], ⟨469, true, (92681/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [67, 77, 32, 34, 35, 10, 76], ⟨679, true, (55203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 18, 86, 45, 14, 63], ⟨456, false, (184147/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 13, 59, 42, 101, 53, 100], ⟨27, true, (55907/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [67, 58, 59, 88, 55, 43], ⟨356, true, (190453/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [23, 16, 88, 89, 90, 33, 22], ⟨468, true, (42357/250000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (42357/250000)⟩, ⟨356, true, (190453/1000000)⟩, ⟨27, true, (55907/250000)⟩, ⟨456, false, (184147/500000)⟩, ⟨679, true, (55203/500000)⟩, ⟨469, true, (92681/250000)⟩, ⟨467, true, (139619/1000000)⟩, ⟨368, true, (29499/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [67, 16, 87, 44, 55, 59, 28], ⟨78, true, (101889/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 82, 87, 42, 48, 29, 101], ⟨17, true, (14837/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 83, 85, 44, 59, 55, 54], ⟨137, true, (383899/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 84, 86, 45, 4, 10, 92], ⟨367, true, (13823/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [68, 85, 87, 46, 26, 86, 21], ⟨167, true, (81573/500000)⟩⟩, ⟨.polynomial 62, [1, 89], ⟨35, true, (355217/500000)⟩⟩, ⟨.polynomial 63, [90, 19], ⟨58, true, (187581/250000)⟩⟩, ⟨.polynomial 64, [101, 11], ⟨249, true, (44391/62500)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (44391/62500)⟩, ⟨58, true, (187581/250000)⟩, ⟨35, true, (355217/500000)⟩, ⟨167, true, (81573/500000)⟩, ⟨367, true, (13823/125000)⟩, ⟨137, true, (383899/1000000)⟩, ⟨17, true, (14837/100000)⟩, ⟨78, true, (101889/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 65, [4, 92], ⟨135, true, (355217/500000)⟩⟩, ⟨.polynomial 0, [11, 110, 104], ⟨25, true, (102407/250000)⟩⟩, ⟨.polynomial 66, [56, 43, 6], ⟨37, true, (389453/1000000)⟩⟩, ⟨.polynomial 67, [113, 110, 11], ⟨48, true, (88857/250000)⟩⟩, ⟨.polynomial 70, [22, 111, 94], ⟨18, true, (327947/1000000)⟩⟩, ⟨.polynomial 114, [112, 22, 49], ⟨89, true, (6861/12500)⟩⟩, ⟨.polynomial 71, [22, 110, 15], ⟨235, true, (51817/125000)⟩⟩, ⟨.polynomial 72, [23, 109, 11], ⟨237, true, (334667/1000000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (334667/1000000)⟩, ⟨235, true, (51817/125000)⟩, ⟨89, true, (6861/12500)⟩, ⟨18, true, (327947/1000000)⟩, ⟨48, true, (88857/250000)⟩, ⟨37, true, (389453/1000000)⟩, ⟨25, true, (102407/250000)⟩, ⟨135, true, (355217/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (334667/1000000)⟩, ⟨235, true, (51817/125000)⟩, ⟨89, true, (6861/12500)⟩, ⟨18, true, (327947/1000000)⟩, ⟨48, true, (88857/250000)⟩, ⟨37, true, (389453/1000000)⟩, ⟨25, true, (102407/250000)⟩, ⟨135, true, (355217/500000)⟩, ⟨249, true, (44391/62500)⟩, ⟨58, true, (187581/250000)⟩, ⟨35, true, (355217/500000)⟩, ⟨167, true, (81573/500000)⟩, ⟨367, true, (13823/125000)⟩, ⟨137, true, (383899/1000000)⟩, ⟨17, true, (14837/100000)⟩, ⟨78, true, (101889/250000)⟩, ⟨27, true, (55907/250000)⟩, ⟨456, false, (184147/500000)⟩, ⟨679, true, (55203/500000)⟩, ⟨469, true, (92681/250000)⟩, ⟨467, true, (139619/1000000)⟩, ⟨368, true, (29499/250000)⟩, ⟨56, false, (251497/500000)⟩, ⟨178, false, (447527/1000000)⟩, ⟨678, true, (75237/500000)⟩, ⟨568, true, (54863/200000)⟩, ⟨179, true, (12393/100000)⟩, ⟨157, true, (105099/1000000)⟩, ⟨169, true, (3212/15625)⟩, ⟨135, false, (857553/1000000)⟩, ⟨134, false, (85241/125000)⟩, ⟨189, false, (150167/250000)⟩, ⟨359, true, (409769/1000000)⟩, ⟨289, true, (517879/1000000)⟩, ⟨89, false, (426511/500000)⟩, ⟨568, false, (219423/500000)⟩, ⟨56, true, (338463/1000000)⟩, ⟨45, true, (15369/40000)⟩, ⟨37, false, (146621/250000)⟩, ⟨148, true, (154357/500000)⟩, ⟨59, true, (29297/200000)⟩, ⟨268, true, (63201/500000)⟩, ⟨47, true, (8481/50000)⟩, ⟨357, true, (178351/1000000)⟩, ⟨345, true, (142447/1000000)⟩, ⟨38, true, (112193/1000000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 42, 43, 45, 46, 47, 48, 50, 51, 53, 59, 61, 64, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [80, 77, 20], ⟨247, true, (325619/1000000)⟩⟩, ⟨.polynomial 74, [78, 42, 25], ⟨278, true, (92469/250000)⟩⟩, ⟨.polynomial 77, [75, 23, 67], ⟨138, true, (75999/250000)⟩⟩, ⟨.polynomial 78, [76, 75, 31], ⟨139, true, (24473/62500)⟩⟩, ⟨.polynomial 79, [74, 73, 30], ⟨149, true, (30993/100000)⟩⟩, ⟨.polynomial 80, [32, 72, 16], ⟨156, true, (72249/200000)⟩⟩, ⟨.polynomial 81, [73, 72, 24], ⟨569, true, (148203/500000)⟩⟩, ⟨.polynomial 6, [94, 16, 13, 52, 69], ⟨28, true, (67459/500000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (67459/500000)⟩, ⟨569, true, (148203/500000)⟩, ⟨156, true, (72249/200000)⟩, ⟨149, true, (30993/100000)⟩, ⟨139, true, (24473/62500)⟩, ⟨138, true, (75999/250000)⟩, ⟨278, true, (92469/250000)⟩, ⟨247, true, (325619/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 8, [17, 91, 48, 11, 42], ⟨15, true, (3453/25000)⟩⟩, ⟨.polynomial 10, [53, 6, 83, 16, 39], ⟨358, true, (40097/250000)⟩⟩, ⟨.polynomial 12, [85, 7, 84, 23, 40], ⟨378, true, (85579/500000)⟩⟩, ⟨.polynomial 82, [18, 23, 54, 84, 63], ⟨356, true, (192041/1000000)⟩⟩, ⟨.polynomial 108, [22, 83, 49, 2, 72], ⟨345, true, (36681/250000)⟩⟩, ⟨.polynomial 85, [16, 8, 96, 52, 44], ⟨14, true, (21701/100000)⟩⟩, ⟨.polynomial 86, [50, 35, 96, 2, 49], ⟨36, true, (65851/500000)⟩⟩, ⟨.polynomial 87, [51, 80, 97, 9, 50], ⟨16, true, (148281/1000000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (148281/1000000)⟩, ⟨36, true, (65851/500000)⟩, ⟨14, true, (21701/100000)⟩, ⟨345, true, (36681/250000)⟩, ⟨356, true, (192041/1000000)⟩, ⟨378, true, (85579/500000)⟩, ⟨358, true, (40097/250000)⟩, ⟨15, true, (3453/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 88, [96, 9, 95, 35, 33], ⟨269, true, (8423/50000)⟩⟩, ⟨.polynomial 89, [22, 95, 101, 17, 80], ⟨357, true, (183279/1000000)⟩⟩, ⟨.polynomial 90, [60, 96, 102, 17, 81], ⟨457, true, (31337/250000)⟩⟩, ⟨.polynomial 91, [35, 89, 33, 18, 75], ⟨47, true, (177273/1000000)⟩⟩, ⟨.polynomial 109, [104, 18, 35, 98, 83], ⟨578, true, (196773/1000000)⟩⟩, ⟨.polynomial 115, [105, 34, 35, 3, 59], ⟨157, true, (107241/1000000)⟩⟩, ⟨.polynomial 116, [22, 0, 100, 35, 78], ⟨357, true, (183643/1000000)⟩⟩, ⟨.polynomial 21, [22, 87, 21, 92, 77], ⟨478, true, (181761/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (181761/1000000)⟩, ⟨357, true, (183643/1000000)⟩, ⟨157, true, (107241/1000000)⟩, ⟨578, true, (196773/1000000)⟩, ⟨47, true, (177273/1000000)⟩, ⟨457, true, (31337/250000)⟩, ⟨357, true, (183279/1000000)⟩, ⟨269, true, (8423/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 117, [16, 14, 33, 105, 81], ⟨38, true, (1774/15625)⟩⟩, ⟨.polynomial 22, [33, 89, 58, 94, 74], ⟨279, true, (193307/1000000)⟩⟩, ⟨.polynomial 92, [94, 11, 22, 62, 58, 10, 55], ⟨69, true, (119841/500000)⟩⟩, ⟨.polynomial 110, [114, 21, 28, 11, 33, 100, 89], ⟨126, true, (77613/500000)⟩⟩, ⟨.polynomial 96, [65, 93, 99, 12, 32, 22, 88], ⟨146, true, (12777/62500)⟩⟩, ⟨.polynomial 97, [116, 54, 30, 111, 35, 50, 91], ⟨268, true, (8189/62500)⟩⟩, ⟨.polynomial 98, [69, 102, 27, 49, 104, 58, 60], ⟨689, true, (235401/1000000)⟩⟩, ⟨.polynomial 111, [22, 95, 99, 46, 114, 10, 54], ⟨59, true, (154287/1000000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (154287/1000000)⟩, ⟨689, true, (235401/1000000)⟩, ⟨268, true, (8189/62500)⟩, ⟨146, true, (12777/62500)⟩, ⟨126, true, (77613/500000)⟩, ⟨69, true, (119841/500000)⟩, ⟨279, true, (193307/1000000)⟩, ⟨38, true, (1774/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨59, true, (154287/1000000)⟩, ⟨689, true, (235401/1000000)⟩, ⟨268, true, (8189/62500)⟩, ⟨146, true, (12777/62500)⟩, ⟨126, true, (77613/500000)⟩, ⟨69, true, (119841/500000)⟩, ⟨279, true, (193307/1000000)⟩, ⟨38, true, (1774/15625)⟩, ⟨478, true, (181761/1000000)⟩, ⟨357, true, (183643/1000000)⟩, ⟨157, true, (107241/1000000)⟩, ⟨578, true, (196773/1000000)⟩, ⟨47, true, (177273/1000000)⟩, ⟨457, true, (31337/250000)⟩, ⟨269, true, (8423/50000)⟩, ⟨16, true, (148281/1000000)⟩, ⟨36, true, (65851/500000)⟩, ⟨14, true, (21701/100000)⟩, ⟨345, true, (36681/250000)⟩, ⟨356, true, (192041/1000000)⟩, ⟨378, true, (85579/500000)⟩, ⟨358, true, (40097/250000)⟩, ⟨15, true, (3453/25000)⟩, ⟨149, true, (30993/100000)⟩, ⟨139, true, (24473/62500)⟩, ⟨138, true, (75999/250000)⟩, ⟨247, true, (325619/1000000)⟩, ⟨237, true, (334667/1000000)⟩, ⟨89, true, (6861/12500)⟩, ⟨18, true, (327947/1000000)⟩, ⟨48, true, (88857/250000)⟩, ⟨25, true, (102407/250000)⟩, ⟨135, true, (355217/500000)⟩, ⟨249, true, (44391/62500)⟩, ⟨58, true, (187581/250000)⟩, ⟨167, true, (81573/500000)⟩, ⟨367, true, (13823/125000)⟩, ⟨137, true, (383899/1000000)⟩, ⟨78, true, (101889/250000)⟩, ⟨56, false, (251497/500000)⟩, ⟨179, true, (12393/100000)⟩, ⟨56, true, (338463/1000000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 47, 54, 58, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 118, [22, 60, 29, 62, 34, 40, 44], ⟨79, true, (83119/500000)⟩⟩, ⟨.polynomial 35, [73, 61, 26, 66, 71, 41, 48], ⟨148, true, (309451/1000000)⟩⟩, ⟨.polynomial 37, [34, 62, 27, 64, 23, 42, 46], ⟨379, true, (69637/500000)⟩⟩, ⟨.polynomial 38, [44, 63, 66, 31, 83, 4, 46], ⟨67, true, (32247/200000)⟩⟩, ⟨.polynomial 112, [62, 84, 13], ⟨37, false, (72649/125000)⟩⟩, ⟨.polynomial 40, [21, 1, 41], ⟨37, true, (403521/1000000)⟩⟩, ⟨.polynomial 41, [18, 86, 19], ⟨45, true, (395621/1000000)⟩⟩, ⟨.polynomial 119, [19, 6, 72], ⟨49, true, (436511/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (436511/1000000)⟩, ⟨45, true, (395621/1000000)⟩, ⟨37, true, (403521/1000000)⟩, ⟨37, false, (72649/125000)⟩, ⟨67, true, (32247/200000)⟩, ⟨379, true, (69637/500000)⟩, ⟨148, true, (309451/1000000)⟩, ⟨79, true, (83119/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [88, 4, 71], ⟨56, true, (69447/200000)⟩⟩, ⟨.polynomial 99, [0, 65, 87], ⟨568, false, (215037/500000)⟩⟩, ⟨.polynomial 113, [90, 66, 21], ⟨78, false, (72567/125000)⟩⟩, ⟨.polynomial 44, [26, 89, 72], ⟨18, true, (334281/1000000)⟩⟩, ⟨.polynomial 100, [90, 17, 13], ⟨89, true, (568083/1000000)⟩⟩, ⟨.polynomial 101, [2, 68, 73], ⟨89, false, (846653/1000000)⟩⟩, ⟨.polynomial 103, [16, 28, 15], ⟨289, true, (106977/200000)⟩⟩, ⟨.polynomial 120, [86, 12, 80], ⟨349, true, (19951/40000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (19951/40000)⟩, ⟨289, true, (106977/200000)⟩, ⟨89, false, (846653/1000000)⟩, ⟨89, true, (568083/1000000)⟩, ⟨18, true, (334281/1000000)⟩, ⟨78, false, (72567/125000)⟩, ⟨568, false, (215037/500000)⟩, ⟨56, true, (69447/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 104, [64, 13, 58], ⟨139, false, (29481/50000)⟩⟩, ⟨.polynomial 105, [30, 83, 27], ⟨145, true, (325589/1000000)⟩⟩, ⟨.polynomial 52, [26, 83, 78], ⟨489, true, (367761/1000000)⟩⟩, ⟨.polynomial 53, [29, 82, 54], ⟨156, true, (363387/1000000)⟩⟩, ⟨.polynomial 54, [31, 82, 80], ⟨589, true, (382773/1000000)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (674411/1000000)⟩⟩, ⟨.polynomial 61, [40], ⟨135, false, (213319/250000)⟩⟩, ⟨.polynomial 61, [55], ⟨345, false, (144783/500000)⟩⟩]
def state42 : List Endpoint := [⟨345, false, (144783/500000)⟩, ⟨135, false, (213319/250000)⟩, ⟨134, false, (674411/1000000)⟩, ⟨589, true, (382773/1000000)⟩, ⟨156, true, (363387/1000000)⟩, ⟨489, true, (367761/1000000)⟩, ⟨145, true, (325589/1000000)⟩, ⟨139, false, (29481/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 43, 15, 40, 103, 48, 88], ⟨169, true, (106927/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [83, 34, 105, 19, 32, 81], ⟨78, false, (115467/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 35, 106, 20, 105, 50, 90], ⟨179, true, (15671/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 63, 23, 43, 61, 48, 38], ⟨568, true, (3511/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [85, 96, 33, 44, 66, 48, 88], ⟨678, true, (38481/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [68, 92, 25, 109, 17, 73, 90], ⟨178, false, (109459/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [86, 2, 108, 21, 86], ⟨56, false, (496429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [87, 3, 109, 22, 31, 18], ⟨69, true, (12157/50000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (12157/50000)⟩, ⟨56, false, (496429/1000000)⟩, ⟨178, false, (109459/250000)⟩, ⟨678, true, (38481/250000)⟩, ⟨568, true, (3511/12500)⟩, ⟨179, true, (15671/125000)⟩, ⟨78, false, (115467/200000)⟩, ⟨169, true, (106927/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [88, 4, 110, 23, 18, 11], ⟨689, false, (188741/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 4, 111, 29, 116, 60, 110], ⟨236, true, (16491/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 37, 38, 110, 111, 104, 59], ⟨368, true, (118033/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [86, 96, 37, 39, 61, 101, 43], ⟨467, true, (4439/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [87, 97, 38, 40, 69, 59, 17], ⟨469, true, (373931/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [88, 98, 39, 41, 43, 10, 97], ⟨679, true, (22359/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 48, 75, 47, 121, 69, 120], ⟨27, true, (117727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 49, 76, 48, 15, 17], ⟨347, false, (52063/125000)⟩⟩]
def state44 : List Endpoint := [⟨347, false, (52063/125000)⟩, ⟨27, true, (117727/500000)⟩, ⟨679, true, (22359/200000)⟩, ⟨469, true, (373931/1000000)⟩, ⟨467, true, (4439/31250)⟩, ⟨368, true, (118033/1000000)⟩, ⟨236, true, (16491/125000)⟩, ⟨689, false, (188741/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [88, 75, 76, 109, 72, 49], ⟨356, true, (96517/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [24, 16, 109, 110, 111, 39, 22], ⟨468, true, (85239/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [88, 52, 108, 55, 72, 76, 30], ⟨78, true, (413489/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [88, 103, 108, 51, 60, 31, 122], ⟨17, true, (4703/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [87, 104, 106, 55, 76, 69, 68], ⟨137, true, (97243/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [88, 105, 107, 56, 4, 10, 113], ⟨367, true, (1387/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [89, 106, 108, 57, 26, 107, 21], ⟨167, true, (168551/1000000)⟩⟩, ⟨.polynomial 62, [1, 110], ⟨35, true, (71081/100000)⟩⟩]
def state45 : List Endpoint := [⟨35, true, (71081/100000)⟩, ⟨167, true, (168551/1000000)⟩, ⟨367, true, (1387/12500)⟩, ⟨137, true, (97243/250000)⟩, ⟨17, true, (4703/31250)⟩, ⟨78, true, (413489/1000000)⟩, ⟨468, true, (85239/500000)⟩, ⟨356, true, (96517/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨35, true, (71081/100000)⟩, ⟨167, true, (168551/1000000)⟩, ⟨367, true, (1387/12500)⟩, ⟨137, true, (97243/250000)⟩, ⟨17, true, (4703/31250)⟩, ⟨78, true, (413489/1000000)⟩, ⟨468, true, (85239/500000)⟩, ⟨356, true, (96517/500000)⟩, ⟨347, false, (52063/125000)⟩, ⟨27, true, (117727/500000)⟩, ⟨679, true, (22359/200000)⟩, ⟨469, true, (373931/1000000)⟩, ⟨467, true, (4439/31250)⟩, ⟨368, true, (118033/1000000)⟩, ⟨236, true, (16491/125000)⟩, ⟨689, false, (188741/500000)⟩, ⟨69, true, (12157/50000)⟩, ⟨56, false, (496429/1000000)⟩, ⟨178, false, (109459/250000)⟩, ⟨678, true, (38481/250000)⟩, ⟨568, true, (3511/12500)⟩, ⟨179, true, (15671/125000)⟩, ⟨169, true, (106927/500000)⟩, ⟨134, false, (674411/1000000)⟩, ⟨349, true, (19951/40000)⟩, ⟨289, true, (106977/200000)⟩, ⟨89, false, (846653/1000000)⟩, ⟨18, true, (334281/1000000)⟩, ⟨568, false, (215037/500000)⟩, ⟨56, true, (69447/200000)⟩, ⟨49, true, (436511/1000000)⟩, ⟨45, true, (395621/1000000)⟩, ⟨37, false, (72649/125000)⟩, ⟨67, true, (32247/200000)⟩, ⟨379, true, (69637/500000)⟩, ⟨148, true, (309451/1000000)⟩, ⟨59, true, (154287/1000000)⟩, ⟨689, true, (235401/1000000)⟩, ⟨268, true, (8189/62500)⟩, ⟨38, true, (1774/15625)⟩, ⟨357, true, (183643/1000000)⟩, ⟨157, true, (107241/1000000)⟩, ⟨47, true, (177273/1000000)⟩, ⟨36, true, (65851/500000)⟩, ⟨345, true, (36681/250000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 32, 33, 34, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 55, 57, 58, 60, 64, 66, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [66, 19], ⟨58, true, (376887/500000)⟩⟩, ⟨.polynomial 64, [77, 11], ⟨249, true, (142329/200000)⟩⟩, ⟨.polynomial 65, [4, 68], ⟨135, true, (71081/100000)⟩⟩, ⟨.polynomial 0, [12, 86, 80], ⟨25, true, (210727/500000)⟩⟩, ⟨.polynomial 66, [47, 37, 6], ⟨37, true, (403897/1000000)⟩⟩, ⟨.polynomial 67, [89, 86, 11], ⟨48, true, (178239/500000)⟩⟩, ⟨.polynomial 114, [87, 22, 43], ⟨89, true, (571541/1000000)⟩⟩, ⟨.polynomial 71, [21, 85, 14], ⟨235, true, (208981/500000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (208981/500000)⟩, ⟨89, true, (571541/1000000)⟩, ⟨48, true, (178239/500000)⟩, ⟨37, true, (403897/1000000)⟩, ⟨25, true, (210727/500000)⟩, ⟨135, true, (71081/100000)⟩, ⟨249, true, (142329/200000)⟩, ⟨58, true, (376887/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [22, 84, 10], ⟨237, true, (20993/62500)⟩⟩, ⟨.polynomial 73, [88, 85, 21], ⟨247, true, (20503/62500)⟩⟩, ⟨.polynomial 74, [86, 48, 29], ⟨278, true, (94487/250000)⟩⟩, ⟨.polynomial 77, [83, 24, 75], ⟨138, true, (304033/1000000)⟩⟩, ⟨.polynomial 78, [84, 83, 34], ⟨139, true, (199927/500000)⟩⟩, ⟨.polynomial 79, [82, 81, 34], ⟨149, true, (38921/125000)⟩⟩, ⟨.polynomial 80, [55, 80, 15], ⟨156, true, (46099/125000)⟩⟩, ⟨.polynomial 81, [81, 80, 25], ⟨569, true, (59559/200000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (59559/200000)⟩, ⟨156, true, (46099/125000)⟩, ⟨149, true, (38921/125000)⟩, ⟨139, true, (199927/500000)⟩, ⟨138, true, (304033/1000000)⟩, ⟨278, true, (94487/250000)⟩, ⟨247, true, (20503/62500)⟩, ⟨237, true, (20993/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 6, [102, 15, 12, 55, 77], ⟨28, true, (68749/500000)⟩⟩, ⟨.polynomial 8, [16, 99, 53, 44, 43], ⟨15, true, (71857/500000)⟩⟩, ⟨.polynomial 10, [62, 6, 91, 15, 41], ⟨358, true, (41041/250000)⟩⟩, ⟨.polynomial 12, [93, 7, 92, 22, 42], ⟨378, true, (8689/50000)⟩⟩, ⟨.polynomial 82, [17, 22, 60, 92, 71], ⟨356, true, (193657/1000000)⟩⟩, ⟨.polynomial 108, [21, 91, 52, 2, 80], ⟨345, true, (150581/1000000)⟩⟩, ⟨.polynomial 86, [51, 35, 103, 1, 50], ⟨36, true, (68587/500000)⟩⟩, ⟨.polynomial 87, [52, 87, 104, 8, 51], ⟨16, true, (30967/200000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (30967/200000)⟩, ⟨36, true, (68587/500000)⟩, ⟨345, true, (150581/1000000)⟩, ⟨356, true, (193657/1000000)⟩, ⟨378, true, (8689/50000)⟩, ⟨358, true, (41041/250000)⟩, ⟨15, true, (71857/500000)⟩, ⟨28, true, (68749/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 121, [53, 61, 105, 8, 52], ⟨69, true, (127227/500000)⟩⟩, ⟨.polynomial 89, [20, 102, 108, 16, 87], ⟨357, true, (46811/250000)⟩⟩, ⟨.polynomial 90, [68, 103, 109, 16, 88], ⟨457, true, (1279/10000)⟩⟩, ⟨.polynomial 91, [36, 96, 31, 17, 82], ⟨47, true, (22851/125000)⟩⟩, ⟨.polynomial 109, [111, 17, 33, 105, 90], ⟨578, true, (100159/500000)⟩⟩, ⟨.polynomial 115, [112, 32, 33, 3, 61], ⟨157, true, (110727/1000000)⟩⟩, ⟨.polynomial 116, [21, 0, 107, 33, 85], ⟨357, true, (5881/31250)⟩⟩, ⟨.polynomial 21, [21, 94, 20, 99, 84], ⟨478, true, (92253/500000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (92253/500000)⟩, ⟨357, true, (5881/31250)⟩, ⟨157, true, (110727/1000000)⟩, ⟨578, true, (100159/500000)⟩, ⟨47, true, (22851/125000)⟩, ⟨457, true, (1279/10000)⟩, ⟨357, true, (46811/250000)⟩, ⟨69, true, (127227/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 117, [15, 13, 31, 112, 88], ⟨38, true, (115093/1000000)⟩⟩, ⟨.polynomial 22, [31, 96, 58, 101, 81], ⟨279, true, (98101/500000)⟩⟩, ⟨.polynomial 122, [102, 48, 68, 113, 58, 110, 42], ⟨269, true, (6877/40000)⟩⟩, ⟨.polynomial 123, [31, 37, 112, 12, 118, 49, 97], ⟨356, true, (24423/125000)⟩⟩, ⟨.polynomial 110, [122, 21, 28, 12, 32, 108, 97], ⟨126, true, (20139/125000)⟩⟩, ⟨.polynomial 96, [68, 101, 107, 13, 31, 22, 96], ⟨146, true, (209877/1000000)⟩⟩, ⟨.polynomial 97, [124, 58, 30, 119, 34, 51, 99], ⟨268, true, (16719/125000)⟩⟩, ⟨.polynomial 124, [25, 120, 121, 45, 69, 103, 54], ⟨14, true, (45251/200000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (45251/200000)⟩, ⟨268, true, (16719/125000)⟩, ⟨146, true, (209877/1000000)⟩, ⟨126, true, (20139/125000)⟩, ⟨356, true, (24423/125000)⟩, ⟨269, true, (6877/40000)⟩, ⟨279, true, (98101/500000)⟩, ⟨38, true, (115093/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨14, true, (45251/200000)⟩, ⟨268, true, (16719/125000)⟩, ⟨146, true, (209877/1000000)⟩, ⟨126, true, (20139/125000)⟩, ⟨356, true, (24423/125000)⟩, ⟨269, true, (6877/40000)⟩, ⟨279, true, (98101/500000)⟩, ⟨38, true, (115093/1000000)⟩, ⟨478, true, (92253/500000)⟩, ⟨357, true, (5881/31250)⟩, ⟨157, true, (110727/1000000)⟩, ⟨578, true, (100159/500000)⟩, ⟨47, true, (22851/125000)⟩, ⟨457, true, (1279/10000)⟩, ⟨69, true, (127227/500000)⟩, ⟨16, true, (30967/200000)⟩, ⟨36, true, (68587/500000)⟩, ⟨345, true, (150581/1000000)⟩, ⟨378, true, (8689/50000)⟩, ⟨358, true, (41041/250000)⟩, ⟨15, true, (71857/500000)⟩, ⟨149, true, (38921/125000)⟩, ⟨139, true, (199927/500000)⟩, ⟨138, true, (304033/1000000)⟩, ⟨247, true, (20503/62500)⟩, ⟨237, true, (20993/62500)⟩, ⟨89, true, (571541/1000000)⟩, ⟨48, true, (178239/500000)⟩, ⟨25, true, (210727/500000)⟩, ⟨135, true, (71081/100000)⟩, ⟨249, true, (142329/200000)⟩, ⟨58, true, (376887/500000)⟩, ⟨167, true, (168551/1000000)⟩, ⟨367, true, (1387/12500)⟩, ⟨137, true, (97243/250000)⟩, ⟨78, true, (413489/1000000)⟩, ⟨469, true, (373931/1000000)⟩, ⟨56, false, (496429/1000000)⟩, ⟨178, false, (109459/250000)⟩, ⟨179, true, (15671/125000)⟩, ⟨169, true, (106927/500000)⟩, ⟨134, false, (674411/1000000)⟩, ⟨18, true, (334281/1000000)⟩, ⟨56, true, (69447/200000)⟩, ⟨148, true, (309451/1000000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 30, 31, 33, 34, 36, 37, 38, 39, 41, 42, 43, 45, 51, 57, 58, 61, 62, 63, 67, 69, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 98, [44, 71, 23, 36, 73, 40, 41], ⟨689, true, (48147/200000)⟩⟩, ⟨.polynomial 111, [21, 64, 68, 36, 83, 12, 39], ⟨59, true, (160903/1000000)⟩⟩, ⟨.polynomial 118, [22, 65, 44, 67, 33, 41, 49], ⟨79, true, (84717/500000)⟩⟩, ⟨.polynomial 35, [78, 66, 26, 71, 76, 42, 53], ⟨148, true, (4843/15625)⟩⟩, ⟨.polynomial 37, [33, 67, 27, 69, 23, 43, 51], ⟨379, true, (7009/50000)⟩⟩, ⟨.polynomial 38, [48, 68, 71, 31, 88, 4, 51], ⟨67, true, (33303/200000)⟩⟩, ⟨.polynomial 112, [67, 89, 15], ⟨37, false, (576643/1000000)⟩⟩, ⟨.polynomial 40, [23, 1, 40], ⟨37, true, (414649/1000000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (414649/1000000)⟩, ⟨37, false, (576643/1000000)⟩, ⟨67, true, (33303/200000)⟩, ⟨379, true, (7009/50000)⟩, ⟨148, true, (4843/15625)⟩, ⟨79, true, (84717/500000)⟩, ⟨59, true, (160903/1000000)⟩, ⟨689, true, (48147/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 41, [20, 91, 21], ⟨45, true, (100927/250000)⟩⟩, ⟨.polynomial 43, [92, 3, 75], ⟨56, true, (70503/200000)⟩⟩, ⟨.polynomial 99, [0, 69, 91], ⟨568, false, (212397/500000)⟩⟩, ⟨.polynomial 113, [94, 70, 22], ⟨78, false, (576991/1000000)⟩⟩, ⟨.polynomial 44, [27, 93, 76], ⟨18, true, (68167/200000)⟩⟩, ⟨.polynomial 100, [94, 27, 12], ⟨89, true, (588189/1000000)⟩⟩, ⟨.polynomial 101, [2, 72, 77], ⟨89, false, (210777/250000)⟩⟩, ⟨.polynomial 103, [16, 20, 14], ⟨289, true, (136603/250000)⟩⟩]
def state52 : List Endpoint := [⟨289, true, (136603/250000)⟩, ⟨89, false, (210777/250000)⟩, ⟨89, true, (588189/1000000)⟩, ⟨18, true, (68167/200000)⟩, ⟨78, false, (576991/1000000)⟩, ⟨568, false, (212397/500000)⟩, ⟨56, true, (70503/200000)⟩, ⟨45, true, (100927/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 120, [90, 11, 84], ⟨349, true, (499681/1000000)⟩⟩, ⟨.polynomial 105, [30, 86, 27], ⟨145, true, (331627/1000000)⟩⟩, ⟨.polynomial 52, [26, 86, 81], ⟨489, true, (185253/500000)⟩⟩, ⟨.polynomial 53, [29, 85, 51], ⟨156, true, (186139/500000)⟩⟩, ⟨.polynomial 55, [58, 65, 83], ⟨189, false, (578267/1000000)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (668373/1000000)⟩⟩, ⟨.polynomial 61, [39], ⟨135, false, (849419/1000000)⟩⟩, ⟨.polynomial 61, [52], ⟨345, false, (28919/100000)⟩⟩]
def state53 : List Endpoint := [⟨345, false, (28919/100000)⟩, ⟨135, false, (849419/1000000)⟩, ⟨134, false, (668373/1000000)⟩, ⟨189, false, (578267/1000000)⟩, ⟨156, true, (186139/500000)⟩, ⟨489, true, (185253/500000)⟩, ⟨145, true, (331627/1000000)⟩, ⟨349, true, (499681/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 28, 14, 40, 106, 46, 91], ⟨169, true, (219097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [86, 34, 108, 17, 32, 84], ⟨78, false, (572551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 35, 109, 18, 108, 48, 93], ⟨179, true, (63133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [20, 60, 21, 43, 58, 46, 38], ⟨568, true, (286219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 99, 42, 44, 55, 101, 9], ⟨468, true, (172439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 100, 43, 45, 64, 47, 92], ⟨678, true, (156937/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [67, 96, 24, 113, 17, 77, 94], ⟨178, false, (431553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [90, 3, 112, 21, 90], ⟨56, false, (49109/100000)⟩⟩]
def state54 : List Endpoint := [⟨56, false, (49109/100000)⟩, ⟨178, false, (431553/1000000)⟩, ⟨678, true, (156937/1000000)⟩, ⟨468, true, (172439/1000000)⟩, ⟨568, true, (286219/1000000)⟩, ⟨179, true, (63133/500000)⟩, ⟨78, false, (572551/1000000)⟩, ⟨169, true, (219097/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [91, 4, 113, 22, 30, 18], ⟨69, true, (255437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 3, 114, 27, 119, 58, 113], ⟨236, true, (33113/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 36, 37, 113, 114, 107, 57], ⟨368, true, (118037/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [89, 99, 36, 38, 59, 104, 43], ⟨467, true, (143697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [90, 100, 37, 39, 66, 57, 17], ⟨469, true, (188063/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [91, 101, 38, 40, 43, 10, 100], ⟨679, true, (14057/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 48, 72, 47, 124, 66, 123], ⟨27, true, (243407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 49, 73, 48, 15, 17], ⟨347, false, (407609/1000000)⟩⟩]
def state55 : List Endpoint := [⟨347, false, (407609/1000000)⟩, ⟨27, true, (243407/1000000)⟩, ⟨679, true, (14057/125000)⟩, ⟨469, true, (188063/500000)⟩, ⟨467, true, (143697/1000000)⟩, ⟨368, true, (118037/1000000)⟩, ⟨236, true, (33113/250000)⟩, ⟨69, true, (255437/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨347, false, (407609/1000000)⟩, ⟨27, true, (243407/1000000)⟩, ⟨679, true, (14057/125000)⟩, ⟨469, true, (188063/500000)⟩, ⟨467, true, (143697/1000000)⟩, ⟨368, true, (118037/1000000)⟩, ⟨236, true, (33113/250000)⟩, ⟨69, true, (255437/1000000)⟩, ⟨56, false, (49109/100000)⟩, ⟨178, false, (431553/1000000)⟩, ⟨678, true, (156937/1000000)⟩, ⟨468, true, (172439/1000000)⟩, ⟨568, true, (286219/1000000)⟩, ⟨179, true, (63133/500000)⟩, ⟨78, false, (572551/1000000)⟩, ⟨169, true, (219097/1000000)⟩, ⟨134, false, (668373/1000000)⟩, ⟨189, false, (578267/1000000)⟩, ⟨156, true, (186139/500000)⟩, ⟨489, true, (185253/500000)⟩, ⟨349, true, (499681/1000000)⟩, ⟨289, true, (136603/250000)⟩, ⟨89, false, (210777/250000)⟩, ⟨18, true, (68167/200000)⟩, ⟨568, false, (212397/500000)⟩, ⟨56, true, (70503/200000)⟩, ⟨45, true, (100927/250000)⟩, ⟨37, false, (576643/1000000)⟩, ⟨67, true, (33303/200000)⟩, ⟨379, true, (7009/50000)⟩, ⟨148, true, (4843/15625)⟩, ⟨79, true, (84717/500000)⟩, ⟨59, true, (160903/1000000)⟩, ⟨689, true, (48147/200000)⟩, ⟨14, true, (45251/200000)⟩, ⟨268, true, (16719/125000)⟩, ⟨356, true, (24423/125000)⟩, ⟨38, true, (115093/1000000)⟩, ⟨478, true, (92253/500000)⟩, ⟨157, true, (110727/1000000)⟩, ⟨578, true, (100159/500000)⟩, ⟨47, true, (22851/125000)⟩, ⟨457, true, (1279/10000)⟩, ⟨36, true, (68587/500000)⟩, ⟨345, true, (150581/1000000)⟩, ⟨139, true, (199927/500000)⟩, ⟨138, true, (304033/1000000)⟩, ⟨48, true, (178239/500000)⟩, ⟨135, true, (71081/100000)⟩, ⟨249, true, (142329/200000)⟩, ⟨58, true, (376887/500000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨145, false, (517117/1000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 47, 48, 50, 51, 52, 53, 56, 57, 62, 63, 67, 69, 70, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 39, 75, 42, 47, 50, 23], ⟨78, true, (26153/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [55, 70, 75, 39, 35, 24, 89], ⟨17, true, (152983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [56, 71, 76, 40, 51, 23], ⟨279, true, (198017/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 72, 74, 43, 51, 49, 48], ⟨137, true, (392089/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 73, 75, 44, 40, 9, 81], ⟨367, true, (55649/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 74, 76, 45, 23, 75, 20], ⟨167, true, (172111/1000000)⟩⟩, ⟨.polynomial 62, [1, 78], ⟨35, true, (177787/250000)⟩⟩, ⟨.polynomial 63, [79, 17], ⟨58, true, (756787/1000000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (756787/1000000)⟩, ⟨35, true, (177787/250000)⟩, ⟨167, true, (172111/1000000)⟩, ⟨367, true, (55649/500000)⟩, ⟨137, true, (392089/1000000)⟩, ⟨279, true, (198017/1000000)⟩, ⟨17, true, (152983/1000000)⟩, ⟨78, true, (26153/62500)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [90, 10], ⟨249, true, (356153/500000)⟩⟩, ⟨.polynomial 65, [4, 81], ⟨135, true, (177787/250000)⟩⟩, ⟨.polynomial 0, [11, 99, 93], ⟨25, true, (429407/1000000)⟩⟩, ⟨.polynomial 66, [54, 39, 6], ⟨37, true, (414987/1000000)⟩⟩, ⟨.polynomial 67, [102, 99, 23], ⟨48, true, (358439/1000000)⟩⟩, ⟨.polynomial 114, [100, 20, 46], ⟨89, true, (147293/250000)⟩⟩, ⟨.polynomial 71, [20, 98, 50], ⟨235, true, (105209/250000)⟩⟩, ⟨.polynomial 72, [21, 97, 10], ⟨237, true, (1347/4000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (1347/4000)⟩, ⟨235, true, (105209/250000)⟩, ⟨89, true, (147293/250000)⟩, ⟨48, true, (358439/1000000)⟩, ⟨37, true, (414987/1000000)⟩, ⟨25, true, (429407/1000000)⟩, ⟨135, true, (177787/250000)⟩, ⟨249, true, (356153/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 73, [101, 98, 20], ⟨247, true, (329697/1000000)⟩⟩, ⟨.polynomial 74, [99, 52, 27], ⟨278, true, (383689/1000000)⟩⟩, ⟨.polynomial 77, [96, 23, 88], ⟨138, true, (304037/1000000)⟩⟩, ⟨.polynomial 78, [97, 96, 34], ⟨139, true, (405097/1000000)⟩⟩, ⟨.polynomial 79, [95, 94, 33], ⟨149, true, (156133/500000)⟩⟩, ⟨.polynomial 80, [60, 93, 15], ⟨156, true, (187919/500000)⟩⟩, ⟨.polynomial 81, [94, 93, 24], ⟨569, true, (37307/125000)⟩⟩, ⟨.polynomial 6, [115, 15, 12, 60, 90], ⟨28, true, (139657/1000000)⟩⟩]
def state58 : List Endpoint := [⟨28, true, (139657/1000000)⟩, ⟨569, true, (37307/125000)⟩, ⟨156, true, (187919/500000)⟩, ⟨149, true, (156133/500000)⟩, ⟨139, true, (405097/1000000)⟩, ⟨138, true, (304037/1000000)⟩, ⟨278, true, (383689/1000000)⟩, ⟨247, true, (329697/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 8, [16, 112, 56, 47, 46], ⟨15, true, (37131/250000)⟩⟩, ⟨.polynomial 10, [69, 6, 104, 15, 41], ⟨358, true, (167449/1000000)⟩⟩, ⟨.polynomial 12, [106, 7, 105, 22, 42], ⟨378, true, (35157/200000)⟩⟩, ⟨.polynomial 108, [20, 103, 53, 1, 92], ⟨345, true, (76833/500000)⟩⟩, ⟨.polynomial 85, [51, 7, 116, 58, 45], ⟨14, true, (2339/10000)⟩⟩, ⟨.polynomial 86, [54, 34, 116, 65, 53], ⟨36, true, (17591/125000)⟩⟩, ⟨.polynomial 87, [55, 100, 117, 8, 54], ⟨16, true, (79729/500000)⟩⟩, ⟨.polynomial 121, [56, 64, 118, 8, 55], ⟨69, true, (132557/500000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (132557/500000)⟩, ⟨16, true, (79729/500000)⟩, ⟨36, true, (17591/125000)⟩, ⟨14, true, (2339/10000)⟩, ⟨345, true, (76833/500000)⟩, ⟨378, true, (35157/200000)⟩, ⟨358, true, (167449/1000000)⟩, ⟨15, true, (37131/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 89, [20, 115, 121, 16, 100], ⟨357, true, (190269/1000000)⟩⟩, ⟨.polynomial 90, [74, 116, 122, 16, 101], ⟨457, true, (64859/500000)⟩⟩, ⟨.polynomial 91, [35, 109, 32, 17, 95], ⟨47, true, (37489/200000)⟩⟩, ⟨.polynomial 109, [124, 17, 34, 118, 103], ⟨578, true, (101513/500000)⟩⟩, ⟨.polynomial 125, [125, 33, 67, 119, 104], ⟨579, true, (23251/250000)⟩⟩, ⟨.polynomial 115, [126, 33, 35, 4, 64], ⟨157, true, (113713/1000000)⟩⟩, ⟨.polynomial 116, [22, 0, 121, 34, 99], ⟨357, true, (2397/12500)⟩⟩, ⟨.polynomial 21, [22, 108, 21, 113, 98], ⟨478, true, (186437/1000000)⟩⟩]
def state60 : List Endpoint := [⟨478, true, (186437/1000000)⟩, ⟨357, true, (2397/12500)⟩, ⟨157, true, (113713/1000000)⟩, ⟨579, true, (23251/250000)⟩, ⟨578, true, (101513/500000)⟩, ⟨47, true, (37489/200000)⟩, ⟨457, true, (64859/500000)⟩, ⟨357, true, (190269/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨478, true, (186437/1000000)⟩, ⟨357, true, (2397/12500)⟩, ⟨157, true, (113713/1000000)⟩, ⟨579, true, (23251/250000)⟩, ⟨578, true, (101513/500000)⟩, ⟨47, true, (37489/200000)⟩, ⟨457, true, (64859/500000)⟩, ⟨69, true, (132557/500000)⟩, ⟨16, true, (79729/500000)⟩, ⟨36, true, (17591/125000)⟩, ⟨14, true, (2339/10000)⟩, ⟨345, true, (76833/500000)⟩, ⟨378, true, (35157/200000)⟩, ⟨358, true, (167449/1000000)⟩, ⟨15, true, (37131/250000)⟩, ⟨28, true, (139657/1000000)⟩, ⟨156, true, (187919/500000)⟩, ⟨149, true, (156133/500000)⟩, ⟨139, true, (405097/1000000)⟩, ⟨138, true, (304037/1000000)⟩, ⟨247, true, (329697/1000000)⟩, ⟨237, true, (1347/4000)⟩, ⟨235, true, (105209/250000)⟩, ⟨89, true, (147293/250000)⟩, ⟨48, true, (358439/1000000)⟩, ⟨25, true, (429407/1000000)⟩, ⟨135, true, (177787/250000)⟩, ⟨249, true, (356153/500000)⟩, ⟨58, true, (756787/1000000)⟩, ⟨167, true, (172111/1000000)⟩, ⟨367, true, (55649/500000)⟩, ⟨137, true, (392089/1000000)⟩, ⟨78, true, (26153/62500)⟩, ⟨347, false, (407609/1000000)⟩, ⟨469, true, (188063/500000)⟩, ⟨368, true, (118037/1000000)⟩, ⟨236, true, (33113/250000)⟩, ⟨56, false, (49109/100000)⟩, ⟨178, false, (431553/1000000)⟩, ⟨678, true, (156937/1000000)⟩, ⟨568, true, (286219/1000000)⟩, ⟨179, true, (63133/500000)⟩, ⟨78, false, (572551/1000000)⟩, ⟨169, true, (219097/1000000)⟩, ⟨134, false, (668373/1000000)⟩, ⟨489, true, (185253/500000)⟩, ⟨349, true, (499681/1000000)⟩, ⟨289, true, (136603/250000)⟩, ⟨18, true, (68167/200000)⟩, ⟨56, true, (70503/200000)⟩, ⟨45, true, (100927/250000)⟩, ⟨379, true, (7009/50000)⟩, ⟨148, true, (4843/15625)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 39, 40, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 59, 60, 61, 63, 65, 66, 69, 70, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 117, [15, 13, 28, 86, 63], ⟨38, true, (116451/1000000)⟩⟩, ⟨.polynomial 22, [28, 71, 48, 75, 57], ⟨279, true, (198121/1000000)⟩⟩, ⟨.polynomial 122, [76, 38, 53, 87, 48, 84, 35], ⟨269, true, (17621/100000)⟩⟩, ⟨.polynomial 123, [28, 33, 86, 12, 92, 39, 72], ⟨356, true, (199213/1000000)⟩⟩, ⟨.polynomial 110, [96, 20, 26, 12, 29, 82, 72], ⟨126, true, (6621/40000)⟩⟩, ⟨.polynomial 96, [55, 76, 81, 13, 29, 21, 71], ⟨146, true, (26871/125000)⟩⟩, ⟨.polynomial 97, [98, 46, 28, 93, 31, 41, 74], ⟨268, true, (135739/1000000)⟩⟩, ⟨.polynomial 98, [59, 84, 26, 41, 86, 50, 51], ⟨689, true, (24471/100000)⟩⟩]
def state61 : List Endpoint := [⟨689, true, (24471/100000)⟩, ⟨268, true, (135739/1000000)⟩, ⟨146, true, (26871/125000)⟩, ⟨126, true, (6621/40000)⟩, ⟨356, true, (199213/1000000)⟩, ⟨269, true, (17621/100000)⟩, ⟨279, true, (198121/1000000)⟩, ⟨38, true, (116451/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 111, [22, 78, 81, 40, 96, 12, 46], ⟨59, true, (33187/200000)⟩⟩, ⟨.polynomial 118, [23, 79, 57, 12, 37, 50, 64], ⟨79, true, (172013/1000000)⟩⟩, ⟨.polynomial 35, [91, 80, 29, 84, 89, 51, 67], ⟨148, true, (310259/1000000)⟩⟩, ⟨.polynomial 37, [37, 81, 30, 14, 24, 52, 66], ⟨379, true, (28181/200000)⟩⟩, ⟨.polynomial 126, [37, 82, 95, 35, 101, 59, 81], ⟨589, true, (396109/1000000)⟩⟩, ⟨.polynomial 38, [62, 83, 85, 36, 102, 5, 67], ⟨67, true, (21297/125000)⟩⟩, ⟨.polynomial 127, [99, 84, 96, 59, 34, 6, 73], ⟨467, true, (1443/10000)⟩⟩, ⟨.polynomial 112, [83, 104, 16], ⟨37, false, (22923/40000)⟩⟩]
def state62 : List Endpoint := [⟨37, false, (22923/40000)⟩, ⟨467, true, (1443/10000)⟩, ⟨67, true, (21297/125000)⟩, ⟨589, true, (396109/1000000)⟩, ⟨379, true, (28181/200000)⟩, ⟨148, true, (310259/1000000)⟩, ⟨79, true, (172013/1000000)⟩, ⟨59, true, (33187/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 40, [25, 2, 46], ⟨37, true, (211201/500000)⟩⟩, ⟨.polynomial 41, [22, 106, 23], ⟨45, true, (410163/1000000)⟩⟩, ⟨.polynomial 119, [23, 8, 92], ⟨49, true, (226229/500000)⟩⟩, ⟨.polynomial 43, [108, 5, 91], ⟨56, true, (44547/125000)⟩⟩, ⟨.polynomial 99, [0, 86, 107], ⟨568, false, (420933/1000000)⟩⟩, ⟨.polynomial 44, [29, 108, 92], ⟨18, true, (172729/500000)⟩⟩, ⟨.polynomial 45, [8, 109, 61], ⟨78, true, (420313/1000000)⟩⟩, ⟨.polynomial 100, [110, 30, 15], ⟨89, true, (75353/125000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (75353/125000)⟩, ⟨78, true, (420313/1000000)⟩, ⟨18, true, (172729/500000)⟩, ⟨568, false, (420933/1000000)⟩, ⟨56, true, (44547/125000)⟩, ⟨49, true, (226229/500000)⟩, ⟨45, true, (410163/1000000)⟩, ⟨37, true, (211201/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 101, [66, 89, 94], ⟨89, false, (209667/250000)⟩⟩, ⟨.polynomial 128, [110, 107, 10], ⟨247, true, (3303/10000)⟩⟩, ⟨.polynomial 103, [19, 23, 18], ⟨289, true, (556659/1000000)⟩⟩, ⟨.polynomial 120, [107, 15, 101], ⟨349, true, (250203/500000)⟩⟩, ⟨.polynomial 105, [34, 103, 30], ⟨145, true, (336431/1000000)⟩⟩, ⟨.polynomial 52, [29, 103, 99], ⟨489, true, (372437/1000000)⟩⟩, ⟨.polynomial 53, [32, 102, 59], ⟨156, true, (47353/125000)⟩⟩, ⟨.polynomial 55, [69, 84, 101], ⟨189, false, (35749/62500)⟩⟩]
def state64 : List Endpoint := [⟨189, false, (35749/62500)⟩, ⟨156, true, (47353/125000)⟩, ⟨489, true, (372437/1000000)⟩, ⟨145, true, (336431/1000000)⟩, ⟨349, true, (250203/500000)⟩, ⟨289, true, (556659/1000000)⟩, ⟨247, true, (3303/10000)⟩, ⟨89, false, (209667/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 60, [3], ⟨134, false, (663569/1000000)⟩⟩, ⟨.polynomial 61, [44], ⟨135, false, (423167/500000)⟩⟩, ⟨.polynomial 61, [60], ⟨345, false, (72213/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [103, 31, 15, 44, 123, 53, 108], ⟨169, true, (3479/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [104, 37, 125, 19, 35, 102], ⟨78, false, (35549/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [105, 38, 126, 20, 125, 55, 110], ⟨179, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 68, 24, 47, 66, 51, 42], ⟨568, true, (290641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [106, 116, 46, 48, 63, 118, 9], ⟨468, true, (43567/250000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (43567/250000)⟩, ⟨568, true, (290641/1000000)⟩, ⟨179, true, (25367/200000)⟩, ⟨78, false, (35549/62500)⟩, ⟨169, true, (3479/15625)⟩, ⟨345, false, (72213/250000)⟩, ⟨135, false, (423167/500000)⟩, ⟨134, false, (663569/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (43567/250000)⟩, ⟨568, true, (290641/1000000)⟩, ⟨179, true, (25367/200000)⟩, ⟨78, false, (35549/62500)⟩, ⟨169, true, (3479/15625)⟩, ⟨345, false, (72213/250000)⟩, ⟨135, false, (423167/500000)⟩, ⟨134, false, (663569/1000000)⟩, ⟨189, false, (35749/62500)⟩, ⟨156, true, (47353/125000)⟩, ⟨489, true, (372437/1000000)⟩, ⟨145, true, (336431/1000000)⟩, ⟨349, true, (250203/500000)⟩, ⟨289, true, (556659/1000000)⟩, ⟨247, true, (3303/10000)⟩, ⟨89, false, (209667/250000)⟩, ⟨89, true, (75353/125000)⟩, ⟨78, true, (420313/1000000)⟩, ⟨18, true, (172729/500000)⟩, ⟨568, false, (420933/1000000)⟩, ⟨56, true, (44547/125000)⟩, ⟨49, true, (226229/500000)⟩, ⟨45, true, (410163/1000000)⟩, ⟨37, false, (22923/40000)⟩, ⟨67, true, (21297/125000)⟩, ⟨589, true, (396109/1000000)⟩, ⟨379, true, (28181/200000)⟩, ⟨148, true, (310259/1000000)⟩, ⟨79, true, (172013/1000000)⟩, ⟨59, true, (33187/200000)⟩, ⟨689, true, (24471/100000)⟩, ⟨268, true, (135739/1000000)⟩, ⟨146, true, (26871/125000)⟩, ⟨126, true, (6621/40000)⟩, ⟨356, true, (199213/1000000)⟩, ⟨279, true, (198121/1000000)⟩, ⟨38, true, (116451/1000000)⟩, ⟨478, true, (186437/1000000)⟩, ⟨357, true, (2397/12500)⟩, ⟨157, true, (113713/1000000)⟩, ⟨579, true, (23251/250000)⟩, ⟨578, true, (101513/500000)⟩, ⟨47, true, (37489/200000)⟩, ⟨69, true, (132557/500000)⟩, ⟨36, true, (17591/125000)⟩, ⟨14, true, (2339/10000)⟩, ⟨345, true, (76833/500000)⟩, ⟨378, true, (35157/200000)⟩, ⟨149, true, (156133/500000)⟩, ⟨139, true, (405097/1000000)⟩, ⟨138, true, (304037/1000000)⟩, ⟨237, true, (1347/4000)⟩, ⟨25, true, (429407/1000000)⟩, ⟨135, true, (177787/250000)⟩, ⟨249, true, (356153/500000)⟩, ⟨167, true, (172111/1000000)⟩, ⟨367, true, (55649/500000)⟩, ⟨137, true, (392089/1000000)⟩, ⟨56, false, (49109/100000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨124, false, (783859/1000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨39, false, (787645322963/1000000000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 50, 51, 52, 57, 58, 59, 61, 65, 66, 67, 69, 70, 71, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 83, 43, 44, 17, 47, 76], ⟨678, true, (159511/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [59, 79, 25, 96, 19, 62, 78], ⟨178, false, (213227/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [74, 3, 95, 22, 17, 27], ⟨689, false, (181651/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 2, 96, 27, 101, 54, 95], ⟨236, true, (66427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 36, 37, 95, 96, 89, 54], ⟨368, true, (59019/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [72, 82, 36, 38, 19, 86, 42], ⟨467, true, (144989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [73, 83, 37, 39, 60, 54, 16], ⟨469, true, (47199/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [74, 84, 38, 40, 42, 9, 83], ⟨679, true, (56451/500000)⟩⟩]
def state66 : List Endpoint := [⟨679, true, (56451/500000)⟩, ⟨469, true, (47199/125000)⟩, ⟨467, true, (144989/1000000)⟩, ⟨368, true, (59019/500000)⟩, ⟨236, true, (66427/500000)⟩, ⟨689, false, (181651/500000)⟩, ⟨178, false, (213227/500000)⟩, ⟨678, true, (159511/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 47, 65, 46, 106, 60, 105], ⟨27, true, (4977/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 48, 66, 47, 14, 16], ⟨347, false, (200407/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [74, 65, 66, 94, 17, 91], ⟨146, false, (372499/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [73, 87, 91, 48, 56, 29, 105], ⟨17, true, (77457/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [74, 88, 92, 49, 66, 25], ⟨279, true, (199733/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 89, 53, 54, 66, 63, 62], ⟨137, true, (49273/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 90, 54, 55, 48, 9, 97], ⟨367, true, (13981/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [75, 91, 55, 56, 24, 92, 19], ⟨167, true, (87347/500000)⟩⟩]
def state67 : List Endpoint := [⟨167, true, (87347/500000)⟩, ⟨367, true, (13981/125000)⟩, ⟨137, true, (49273/125000)⟩, ⟨279, true, (199733/1000000)⟩, ⟨17, true, (77457/500000)⟩, ⟨146, false, (372499/1000000)⟩, ⟨347, false, (200407/500000)⟩, ⟨27, true, (4977/20000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 62, [1, 94], ⟨35, true, (355849/500000)⟩⟩, ⟨.polynomial 63, [95, 16], ⟨58, true, (759361/1000000)⟩⟩, ⟨.polynomial 64, [106, 10], ⟨249, true, (44547/62500)⟩⟩, ⟨.polynomial 65, [4, 97], ⟨135, true, (355849/500000)⟩⟩, ⟨.polynomial 0, [11, 115, 109], ⟨25, true, (8697/20000)⟩⟩, ⟨.polynomial 66, [65, 45, 6], ⟨37, true, (52869/125000)⟩⟩, ⟨.polynomial 67, [118, 115, 22], ⟨48, true, (90067/250000)⟩⟩, ⟨.polynomial 129, [47, 116, 22], ⟨78, true, (422887/1000000)⟩⟩]
def state68 : List Endpoint := [⟨78, true, (422887/1000000)⟩, ⟨48, true, (90067/250000)⟩, ⟨37, true, (52869/125000)⟩, ⟨25, true, (8697/20000)⟩, ⟨135, true, (355849/500000)⟩, ⟨249, true, (44547/62500)⟩, ⟨58, true, (759361/1000000)⟩, ⟨35, true, (355849/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 71, [20, 114, 58], ⟨235, true, (425067/1000000)⟩⟩, ⟨.polynomial 72, [21, 113, 10], ⟨237, true, (168851/500000)⟩⟩, ⟨.polynomial 73, [117, 114, 20], ⟨247, true, (330989/1000000)⟩⟩, ⟨.polynomial 74, [115, 58, 26], ⟨278, true, (1553/4000)⟩⟩, ⟨.polynomial 77, [112, 23, 105], ⟨138, true, (152019/500000)⟩⟩, ⟨.polynomial 78, [113, 112, 33], ⟨139, true, (25541/62500)⟩⟩, ⟨.polynomial 79, [111, 110, 32], ⟨149, true, (62567/200000)⟩⟩, ⟨.polynomial 80, [70, 109, 15], ⟨156, true, (381407/1000000)⟩⟩]
def state69 : List Endpoint := [⟨156, true, (381407/1000000)⟩, ⟨149, true, (62567/200000)⟩, ⟨139, true, (25541/62500)⟩, ⟨138, true, (152019/500000)⟩, ⟨278, true, (1553/4000)⟩, ⟨247, true, (330989/1000000)⟩, ⟨237, true, (168851/500000)⟩, ⟨235, true, (425067/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨156, true, (381407/1000000)⟩, ⟨149, true, (62567/200000)⟩, ⟨139, true, (25541/62500)⟩, ⟨138, true, (152019/500000)⟩, ⟨278, true, (1553/4000)⟩, ⟨247, true, (330989/1000000)⟩, ⟨237, true, (168851/500000)⟩, ⟨235, true, (425067/1000000)⟩, ⟨78, true, (422887/1000000)⟩, ⟨48, true, (90067/250000)⟩, ⟨37, true, (52869/125000)⟩, ⟨25, true, (8697/20000)⟩, ⟨135, true, (355849/500000)⟩, ⟨249, true, (44547/62500)⟩, ⟨58, true, (759361/1000000)⟩, ⟨35, true, (355849/500000)⟩, ⟨167, true, (87347/500000)⟩, ⟨367, true, (13981/125000)⟩, ⟨137, true, (49273/125000)⟩, ⟨279, true, (199733/1000000)⟩, ⟨17, true, (77457/500000)⟩, ⟨146, false, (372499/1000000)⟩, ⟨347, false, (200407/500000)⟩, ⟨27, true, (4977/20000)⟩, ⟨679, true, (56451/500000)⟩, ⟨469, true, (47199/125000)⟩, ⟨368, true, (59019/500000)⟩, ⟨236, true, (66427/500000)⟩, ⟨689, false, (181651/500000)⟩, ⟨178, false, (213227/500000)⟩, ⟨678, true, (159511/1000000)⟩, ⟨468, true, (43567/250000)⟩, ⟨568, true, (290641/1000000)⟩, ⟨179, true, (25367/200000)⟩, ⟨78, false, (35549/62500)⟩, ⟨169, true, (3479/15625)⟩, ⟨134, false, (663569/1000000)⟩, ⟨189, false, (35749/62500)⟩, ⟨489, true, (372437/1000000)⟩, ⟨145, true, (336431/1000000)⟩, ⟨349, true, (250203/500000)⟩, ⟨289, true, (556659/1000000)⟩, ⟨89, false, (209667/250000)⟩, ⟨89, true, (75353/125000)⟩, ⟨18, true, (172729/500000)⟩, ⟨568, false, (420933/1000000)⟩, ⟨56, true, (44547/125000)⟩, ⟨49, true, (226229/500000)⟩, ⟨45, true, (410163/1000000)⟩, ⟨37, false, (22923/40000)⟩, ⟨379, true, (28181/200000)⟩, ⟨148, true, (310259/1000000)⟩, ⟨79, true, (172013/1000000)⟩, ⟨59, true, (33187/200000)⟩, ⟨689, true, (24471/100000)⟩, ⟨356, true, (199213/1000000)⟩, ⟨38, true, (116451/1000000)⟩, ⟨579, true, (23251/250000)⟩, ⟨47, true, (37489/200000)⟩, ⟨345, true, (76833/500000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨158, false, (20502436483/25000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨134, true, (482883/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 66, 68, 72, 74, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 81, [77, 57, 24], ⟨569, true, (149453/500000)⟩⟩, ⟨.polynomial 6, [98, 15, 12, 57, 74], ⟨28, true, (28271/200000)⟩⟩, ⟨.polynomial 8, [16, 95, 55, 46, 44], ⟨15, true, (38139/250000)⟩⟩, ⟨.polynomial 10, [62, 6, 87, 15, 39], ⟨358, true, (21269/125000)⟩⟩, ⟨.polynomial 12, [89, 7, 88, 22, 40], ⟨378, true, (22169/125000)⟩⟩, ⟨.polynomial 108, [20, 86, 53, 1, 77], ⟨345, true, (156241/1000000)⟩⟩, ⟨.polynomial 86, [52, 32, 98, 61, 51], ⟨36, true, (35987/250000)⟩⟩, ⟨.polynomial 87, [53, 83, 99, 7, 52], ⟨16, true, (40751/250000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (40751/250000)⟩, ⟨36, true, (35987/250000)⟩, ⟨345, true, (156241/1000000)⟩, ⟨378, true, (22169/125000)⟩, ⟨358, true, (21269/125000)⟩, ⟨15, true, (38139/250000)⟩, ⟨28, true, (28271/200000)⟩, ⟨569, true, (149453/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 121, [54, 62, 100, 7, 53], ⟨69, true, (273219/1000000)⟩⟩, ⟨.polynomial 89, [19, 97, 103, 15, 83], ⟨357, true, (96263/500000)⟩⟩, ⟨.polynomial 90, [68, 98, 104, 15, 84], ⟨457, true, (131219/1000000)⟩⟩, ⟨.polynomial 91, [34, 91, 31, 16, 80], ⟨47, true, (19089/100000)⟩⟩, ⟨.polynomial 109, [106, 16, 20, 100, 86], ⟨578, true, (25663/125000)⟩⟩, ⟨.polynomial 125, [107, 32, 65, 101, 87], ⟨579, true, (94091/1000000)⟩⟩, ⟨.polynomial 115, [108, 32, 34, 4, 63], ⟨157, true, (29003/250000)⟩⟩, ⟨.polynomial 116, [21, 0, 103, 33, 84], ⟨357, true, (194529/1000000)⟩⟩]
def state71 : List Endpoint := [⟨357, true, (194529/1000000)⟩, ⟨157, true, (29003/250000)⟩, ⟨579, true, (94091/1000000)⟩, ⟨578, true, (25663/125000)⟩, ⟨47, true, (19089/100000)⟩, ⟨457, true, (131219/1000000)⟩, ⟨357, true, (96263/500000)⟩, ⟨69, true, (273219/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 21, [21, 91, 20, 95, 83], ⟨478, true, (187967/1000000)⟩⟩, ⟨.polynomial 117, [15, 13, 31, 108, 87], ⟨38, true, (14697/125000)⟩⟩, ⟨.polynomial 22, [31, 93, 59, 97, 81], ⟨279, true, (49951/250000)⟩⟩, ⟨.polynomial 122, [98, 46, 69, 109, 59, 106, 41], ⟨269, true, (179627/1000000)⟩⟩, ⟨.polynomial 123, [31, 37, 108, 13, 114, 47, 94], ⟨356, true, (20243/100000)⟩⟩, ⟨.polynomial 130, [72, 103, 59, 104, 22, 47, 58], ⟨346, true, (175559/1000000)⟩⟩, ⟨.polynomial 110, [119, 22, 29, 14, 33, 105, 95], ⟨126, true, (84631/500000)⟩⟩, ⟨.polynomial 96, [71, 99, 104, 15, 32, 23, 95], ⟨146, true, (54783/250000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (54783/250000)⟩, ⟨126, true, (84631/500000)⟩, ⟨346, true, (175559/1000000)⟩, ⟨356, true, (20243/100000)⟩, ⟨269, true, (179627/1000000)⟩, ⟨279, true, (49951/250000)⟩, ⟨38, true, (14697/125000)⟩, ⟨478, true, (187967/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 131, [121, 9, 31, 44, 35, 42, 97], ⟨127, true, (72289/250000)⟩⟩, ⟨.polynomial 97, [122, 57, 32, 117, 36, 51, 98], ⟨268, true, (68713/500000)⟩⟩, ⟨.polynomial 124, [27, 118, 119, 57, 73, 102, 54], ⟨14, true, (240513/1000000)⟩⟩, ⟨.polynomial 132, [63, 72, 21, 103, 66, 53, 39], ⟨468, false, (316253/1000000)⟩⟩, ⟨.polynomial 98, [79, 110, 31, 53, 112, 63, 64], ⟨689, true, (15481/62500)⟩⟩, ⟨.polynomial 118, [26, 104, 73, 15, 43, 62, 91], ⟨79, true, (21797/125000)⟩⟩, ⟨.polynomial 35, [116, 105, 33, 109, 114, 63, 94], ⟨148, true, (77613/250000)⟩⟩, ⟨.polynomial 37, [43, 106, 34, 17, 27, 64, 93], ⟨379, true, (28381/200000)⟩⟩]
def state73 : List Endpoint := [⟨379, true, (28381/200000)⟩, ⟨148, true, (77613/250000)⟩, ⟨79, true, (21797/125000)⟩, ⟨689, true, (15481/62500)⟩, ⟨468, false, (316253/1000000)⟩, ⟨14, true, (240513/1000000)⟩, ⟨268, true, (68713/500000)⟩, ⟨127, true, (72289/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨379, true, (28381/200000)⟩, ⟨148, true, (77613/250000)⟩, ⟨79, true, (21797/125000)⟩, ⟨689, true, (15481/62500)⟩, ⟨468, false, (316253/1000000)⟩, ⟨14, true, (240513/1000000)⟩, ⟨268, true, (68713/500000)⟩, ⟨127, true, (72289/250000)⟩, ⟨146, true, (54783/250000)⟩, ⟨126, true, (84631/500000)⟩, ⟨346, true, (175559/1000000)⟩, ⟨356, true, (20243/100000)⟩, ⟨269, true, (179627/1000000)⟩, ⟨279, true, (49951/250000)⟩, ⟨38, true, (14697/125000)⟩, ⟨478, true, (187967/1000000)⟩, ⟨357, true, (194529/1000000)⟩, ⟨157, true, (29003/250000)⟩, ⟨579, true, (94091/1000000)⟩, ⟨578, true, (25663/125000)⟩, ⟨47, true, (19089/100000)⟩, ⟨457, true, (131219/1000000)⟩, ⟨69, true, (273219/1000000)⟩, ⟨16, true, (40751/250000)⟩, ⟨36, true, (35987/250000)⟩, ⟨345, true, (156241/1000000)⟩, ⟨378, true, (22169/125000)⟩, ⟨358, true, (21269/125000)⟩, ⟨149, true, (62567/200000)⟩, ⟨139, true, (25541/62500)⟩, ⟨138, true, (152019/500000)⟩, ⟨247, true, (330989/1000000)⟩, ⟨237, true, (168851/500000)⟩, ⟨48, true, (90067/250000)⟩, ⟨25, true, (8697/20000)⟩, ⟨135, true, (355849/500000)⟩, ⟨249, true, (44547/62500)⟩, ⟨58, true, (759361/1000000)⟩, ⟨167, true, (87347/500000)⟩, ⟨367, true, (13981/125000)⟩, ⟨137, true, (49273/125000)⟩, ⟨146, false, (372499/1000000)⟩, ⟨368, true, (59019/500000)⟩, ⟨178, false, (213227/500000)⟩, ⟨678, true, (159511/1000000)⟩, ⟨78, false, (35549/62500)⟩, ⟨489, true, (372437/1000000)⟩, ⟨289, true, (556659/1000000)⟩, ⟨89, true, (75353/125000)⟩, ⟨56, true, (44547/125000)⟩, ⟨179, false, (116715453771/500000000000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨137, false, (247731372549/500000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 33, 34, 35, 37, 38, 41, 43, 44, 45, 46, 48, 49, 50, 53, 58, 61, 62, 66, 70, 73, 75, 78, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 126, [34, 64, 76, 48, 82, 47, 63], ⟨589, true, (25221/62500)⟩⟩, ⟨.polynomial 38, [50, 65, 67, 49, 83, 4, 52], ⟨67, true, (4333/25000)⟩⟩, ⟨.polynomial 127, [80, 66, 77, 48, 33, 5, 57], ⟨467, true, (14603/100000)⟩⟩, ⟨.polynomial 112, [65, 85, 19], ⟨37, false, (285153/500000)⟩⟩, ⟨.polynomial 40, [28, 2, 43], ⟨37, true, (107279/250000)⟩⟩, ⟨.polynomial 133, [1, 65, 5], ⟨39, false, (393759/500000)⟩⟩, ⟨.polynomial 41, [26, 88, 27], ⟨45, true, (415109/1000000)⟩⟩, ⟨.polynomial 119, [27, 9, 75], ⟨49, true, (229133/500000)⟩⟩]
def state74 : List Endpoint := [⟨49, true, (229133/500000)⟩, ⟨45, true, (415109/1000000)⟩, ⟨39, false, (393759/500000)⟩, ⟨37, true, (107279/250000)⟩, ⟨37, false, (285153/500000)⟩, ⟨467, true, (14603/100000)⟩, ⟨67, true, (4333/25000)⟩, ⟨589, true, (25221/62500)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 43, [90, 6, 74], ⟨56, true, (8983/25000)⟩⟩, ⟨.polynomial 99, [0, 70, 89], ⟨568, false, (417989/1000000)⟩⟩, ⟨.polynomial 44, [33, 90, 75], ⟨18, true, (87251/250000)⟩⟩, ⟨.polynomial 45, [9, 91, 55], ⟨78, true, (425831/1000000)⟩⟩, ⟨.polynomial 100, [92, 34, 15], ⟨89, true, (122783/200000)⟩⟩, ⟨.polynomial 101, [58, 73, 77], ⟨89, false, (834901/1000000)⟩⟩, ⟨.polynomial 128, [92, 89, 11], ⟨247, true, (33203/100000)⟩⟩, ⟨.polynomial 134, [91, 22, 32], ⟨125, true, (62271/125000)⟩⟩]
def state75 : List Endpoint := [⟨125, true, (62271/125000)⟩, ⟨247, true, (33203/100000)⟩, ⟨89, false, (834901/1000000)⟩, ⟨89, true, (122783/200000)⟩, ⟨78, true, (425831/1000000)⟩, ⟨18, true, (87251/250000)⟩, ⟨568, false, (417989/1000000)⟩, ⟨56, true, (8983/25000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [22, 28, 19], ⟨289, true, (564749/1000000)⟩⟩, ⟨.polynomial 135, [27, 89, 25], ⟨134, true, (487691/1000000)⟩⟩, ⟨.polynomial 105, [39, 87, 35], ⟨145, true, (340231/1000000)⟩⟩, ⟨.polynomial 136, [60, 23, 84], ⟨148, false, (74469/125000)⟩⟩, ⟨.polynomial 52, [35, 88, 84], ⟨489, true, (373967/1000000)⟩⟩, ⟨.polynomial 53, [38, 87, 59], ⟨156, true, (191853/500000)⟩⟩, ⟨.polynomial 55, [65, 72, 86], ⟨189, false, (113377/200000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (659769/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, false, (659769/1000000)⟩, ⟨189, false, (113377/200000)⟩, ⟨156, true, (191853/500000)⟩, ⟨489, true, (373967/1000000)⟩, ⟨148, false, (74469/125000)⟩, ⟨145, true, (340231/1000000)⟩, ⟨134, true, (487691/1000000)⟩, ⟨289, true, (564749/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 61, [49], ⟨135, false, (843759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 36, 16, 49, 106, 54, 92], ⟨169, true, (112609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [88, 42, 108, 21, 40, 87], ⟨78, false, (565853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 43, 109, 22, 108, 56, 94], ⟨179, true, (127221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [24, 67, 26, 52, 65, 55, 47], ⟨568, true, (294579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [23, 100, 51, 53, 62, 102, 8], ⟨468, true, (175919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [24, 101, 52, 54, 18, 56, 94], ⟨678, true, (161569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [92, 2, 111, 22, 17, 30], ⟨689, false, (357863/1000000)⟩⟩]
def state77 : List Endpoint := [⟨689, false, (357863/1000000)⟩, ⟨678, true, (161569/1000000)⟩, ⟨468, true, (175919/1000000)⟩, ⟨568, true, (294579/1000000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨78, false, (565853/1000000)⟩, ⟨169, true, (112609/500000)⟩, ⟨135, false, (843759/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 1, 112, 30, 117, 64, 111], ⟨236, true, (133217/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [90, 98, 39, 42, 18, 102, 48], ⟨467, true, (29211/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [91, 99, 40, 43, 70, 62, 13], ⟨469, true, (189341/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [92, 100, 41, 44, 48, 7, 99], ⟨679, true, (113271/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 53, 76, 52, 121, 70, 120], ⟨27, true, (7897/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [91, 75, 76, 109, 13, 106], ⟨146, false, (369533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [90, 102, 106, 53, 43, 27, 119], ⟨17, true, (156513/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [91, 103, 107, 54, 75, 22], ⟨279, true, (201077/1000000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (201077/1000000)⟩, ⟨17, true, (156513/1000000)⟩, ⟨146, false, (369533/1000000)⟩, ⟨27, true, (7897/31250)⟩, ⟨679, true, (113271/1000000)⟩, ⟨469, true, (189341/500000)⟩, ⟨467, true, (29211/200000)⟩, ⟨236, true, (133217/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨279, true, (201077/1000000)⟩, ⟨17, true, (156513/1000000)⟩, ⟨146, false, (369533/1000000)⟩, ⟨27, true, (7897/31250)⟩, ⟨679, true, (113271/1000000)⟩, ⟨469, true, (189341/500000)⟩, ⟨467, true, (29211/200000)⟩, ⟨236, true, (133217/1000000)⟩, ⟨689, false, (357863/1000000)⟩, ⟨678, true, (161569/1000000)⟩, ⟨468, true, (175919/1000000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨169, true, (112609/500000)⟩, ⟨134, false, (659769/1000000)⟩, ⟨189, false, (113377/200000)⟩, ⟨156, true, (191853/500000)⟩, ⟨489, true, (373967/1000000)⟩, ⟨148, false, (74469/125000)⟩, ⟨145, true, (340231/1000000)⟩, ⟨134, true, (487691/1000000)⟩, ⟨289, true, (564749/1000000)⟩, ⟨125, true, (62271/125000)⟩, ⟨89, false, (834901/1000000)⟩, ⟨89, true, (122783/200000)⟩, ⟨568, false, (417989/1000000)⟩, ⟨56, true, (8983/25000)⟩, ⟨49, true, (229133/500000)⟩, ⟨45, true, (415109/1000000)⟩, ⟨37, true, (107279/250000)⟩, ⟨37, false, (285153/500000)⟩, ⟨67, true, (4333/25000)⟩, ⟨148, true, (77613/250000)⟩, ⟨79, true, (21797/125000)⟩, ⟨689, true, (15481/62500)⟩, ⟨268, true, (68713/500000)⟩, ⟨356, true, (20243/100000)⟩, ⟨38, true, (14697/125000)⟩, ⟨357, true, (194529/1000000)⟩, ⟨157, true, (29003/250000)⟩, ⟨579, true, (94091/1000000)⟩, ⟨578, true, (25663/125000)⟩, ⟨47, true, (19089/100000)⟩, ⟨345, true, (156241/1000000)⟩, ⟨139, true, (25541/62500)⟩, ⟨138, true, (152019/500000)⟩, ⟨135, true, (355849/500000)⟩, ⟨368, true, (59019/500000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨279, false, (22241/62500)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 33, 35, 36, 38, 41, 42, 43, 46, 51, 54, 56, 57, 58, 59, 60, 65, 69, 70, 75, 82, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 59, 39, 40, 45, 44, 43], ⟨137, true, (395747/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 60, 40, 41, 36, 47, 67], ⟨367, true, (3511/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 61, 41, 42, 17, 62, 14], ⟨167, true, (22083/125000)⟩⟩, ⟨.polynomial 63, [64, 12], ⟨58, true, (761419/1000000)⟩⟩, ⟨.polynomial 64, [74, 8], ⟨249, true, (713121/1000000)⟩⟩, ⟨.polynomial 65, [3, 66], ⟨135, true, (356101/500000)⟩⟩, ⟨.polynomial 0, [9, 83, 77], ⟨25, true, (27419/62500)⟩⟩, ⟨.polynomial 137, [35, 84, 44], ⟨35, true, (143329/200000)⟩⟩]
def state79 : List Endpoint := [⟨35, true, (143329/200000)⟩, ⟨25, true, (27419/62500)⟩, ⟨135, true, (356101/500000)⟩, ⟨249, true, (713121/1000000)⟩, ⟨58, true, (761419/1000000)⟩, ⟨167, true, (22083/125000)⟩, ⟨367, true, (3511/31250)⟩, ⟨137, true, (395747/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 67, [86, 83, 18], ⟨48, true, (361919/1000000)⟩⟩, ⟨.polynomial 129, [39, 84, 18], ⟨78, true, (427889/1000000)⟩⟩, ⟨.polynomial 71, [17, 82, 45], ⟨235, true, (428647/1000000)⟩⟩, ⟨.polynomial 72, [18, 81, 9], ⟨237, true, (338569/1000000)⟩⟩, ⟨.polynomial 73, [85, 82, 18], ⟨247, true, (66411/200000)⟩⟩, ⟨.polynomial 74, [83, 47, 22], ⟨278, true, (78399/200000)⟩⟩, ⟨.polynomial 78, [81, 80, 26], ⟨139, true, (205609/500000)⟩⟩, ⟨.polynomial 79, [79, 78, 26], ⟨149, true, (313221/1000000)⟩⟩]
def state80 : List Endpoint := [⟨149, true, (313221/1000000)⟩, ⟨139, true, (205609/500000)⟩, ⟨278, true, (78399/200000)⟩, ⟨247, true, (66411/200000)⟩, ⟨237, true, (338569/1000000)⟩, ⟨235, true, (428647/1000000)⟩, ⟨78, true, (427889/1000000)⟩, ⟨48, true, (361919/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 80, [54, 77, 13], ⟨156, true, (96419/250000)⟩⟩, ⟨.polynomial 81, [78, 56, 21], ⟨569, true, (150181/500000)⟩⟩, ⟨.polynomial 6, [98, 14, 11, 54, 75], ⟨28, true, (35669/250000)⟩⟩, ⟨.polynomial 10, [61, 63, 87, 13, 32], ⟨358, true, (17239/100000)⟩⟩, ⟨.polynomial 12, [89, 64, 88, 19, 33], ⟨378, true, (89297/500000)⟩⟩, ⟨.polynomial 108, [13, 86, 48, 1, 77], ⟨345, true, (39701/250000)⟩⟩, ⟨.polynomial 86, [47, 68, 97, 57, 46], ⟨36, true, (146509/1000000)⟩⟩, ⟨.polynomial 87, [48, 83, 98, 6, 47], ⟨16, true, (165757/1000000)⟩⟩]
def state81 : List Endpoint := [⟨16, true, (165757/1000000)⟩, ⟨36, true, (146509/1000000)⟩, ⟨345, true, (39701/250000)⟩, ⟨378, true, (89297/500000)⟩, ⟨358, true, (17239/100000)⟩, ⟨28, true, (35669/250000)⟩, ⟨569, true, (150181/500000)⟩, ⟨156, true, (96419/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 121, [49, 57, 99, 6, 48], ⟨69, true, (139879/500000)⟩⟩, ⟨.polynomial 90, [66, 96, 102, 12, 83], ⟨457, true, (3309/25000)⟩⟩, ⟨.polynomial 91, [29, 90, 27, 13, 79], ⟨47, true, (38719/200000)⟩⟩, ⟨.polynomial 109, [104, 13, 17, 98, 85], ⟨578, true, (103759/500000)⟩⟩, ⟨.polynomial 125, [105, 28, 60, 99, 86], ⟨579, true, (95029/1000000)⟩⟩, ⟨.polynomial 115, [106, 28, 30, 66, 58], ⟨157, true, (737/6250)⟩⟩, ⟨.polynomial 116, [18, 0, 101, 29, 83], ⟨357, true, (196817/1000000)⟩⟩, ⟨.polynomial 21, [18, 90, 17, 94, 82], ⟨478, true, (23653/125000)⟩⟩]
def state82 : List Endpoint := [⟨478, true, (23653/125000)⟩, ⟨357, true, (196817/1000000)⟩, ⟨157, true, (737/6250)⟩, ⟨579, true, (95029/1000000)⟩, ⟨578, true, (103759/500000)⟩, ⟨47, true, (38719/200000)⟩, ⟨457, true, (3309/25000)⟩, ⟨69, true, (139879/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 117, [13, 12, 28, 106, 86], ⟨38, true, (118489/1000000)⟩⟩, ⟨.polynomial 22, [28, 92, 53, 96, 81], ⟨279, true, (40227/200000)⟩⟩, ⟨.polynomial 138, [55, 32, 4, 41, 105, 101, 87], ⟨356, true, (4121/20000)⟩⟩, ⟨.polynomial 130, [66, 101, 51, 102, 19, 81, 49], ⟨346, true, (177501/1000000)⟩⟩, ⟨.polynomial 95, [61, 15, 111, 5, 32, 34, 65], ⟨568, true, (294619/1000000)⟩⟩, ⟨.polynomial 110, [117, 20, 26, 13, 30, 104, 94], ⟨126, true, (172199/1000000)⟩⟩, ⟨.polynomial 139, [29, 50, 54, 14, 64, 98, 60], ⟨146, true, (222921/1000000)⟩⟩, ⟨.polynomial 131, [119, 9, 28, 40, 32, 38, 96], ⟨127, true, (293379/1000000)⟩⟩]
def state83 : List Endpoint := [⟨127, true, (293379/1000000)⟩, ⟨146, true, (222921/1000000)⟩, ⟨126, true, (172199/1000000)⟩, ⟨568, true, (294619/1000000)⟩, ⟨346, true, (177501/1000000)⟩, ⟨356, true, (4121/20000)⟩, ⟨279, true, (40227/200000)⟩, ⟨38, true, (118489/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨127, true, (293379/1000000)⟩, ⟨146, true, (222921/1000000)⟩, ⟨126, true, (172199/1000000)⟩, ⟨568, true, (294619/1000000)⟩, ⟨346, true, (177501/1000000)⟩, ⟨356, true, (4121/20000)⟩, ⟨279, true, (40227/200000)⟩, ⟨38, true, (118489/1000000)⟩, ⟨478, true, (23653/125000)⟩, ⟨357, true, (196817/1000000)⟩, ⟨157, true, (737/6250)⟩, ⟨579, true, (95029/1000000)⟩, ⟨578, true, (103759/500000)⟩, ⟨47, true, (38719/200000)⟩, ⟨457, true, (3309/25000)⟩, ⟨69, true, (139879/500000)⟩, ⟨16, true, (165757/1000000)⟩, ⟨36, true, (146509/1000000)⟩, ⟨345, true, (39701/250000)⟩, ⟨378, true, (89297/500000)⟩, ⟨149, true, (313221/1000000)⟩, ⟨139, true, (205609/500000)⟩, ⟨247, true, (66411/200000)⟩, ⟨237, true, (338569/1000000)⟩, ⟨235, true, (428647/1000000)⟩, ⟨25, true, (27419/62500)⟩, ⟨135, true, (356101/500000)⟩, ⟨249, true, (713121/1000000)⟩, ⟨167, true, (22083/125000)⟩, ⟨367, true, (3511/31250)⟩, ⟨137, true, (395747/1000000)⟩, ⟨146, false, (369533/1000000)⟩, ⟨469, true, (189341/500000)⟩, ⟨689, false, (357863/1000000)⟩, ⟨678, true, (161569/1000000)⟩, ⟨468, true, (175919/1000000)⟩, ⟨179, true, (127221/1000000)⟩, ⟨169, true, (112609/500000)⟩, ⟨134, false, (659769/1000000)⟩, ⟨489, true, (373967/1000000)⟩, ⟨148, false, (74469/125000)⟩, ⟨145, true, (340231/1000000)⟩, ⟨134, true, (487691/1000000)⟩, ⟨89, true, (122783/200000)⟩, ⟨568, false, (417989/1000000)⟩, ⟨56, true, (8983/25000)⟩, ⟨49, true, (229133/500000)⟩, ⟨148, true, (77613/250000)⟩, ⟨138, true, (152019/500000)⟩, ⟨368, true, (59019/500000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨379, false, (34215856733/125000000000)⟩, ⟨289, false, (171567/200000)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 27, 28, 29, 33, 34, 35, 37, 38, 39, 42, 45, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 63, 64, 65, 66, 71, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 97, [79, 3, 24, 75, 25, 49, 59], ⟨268, true, (17347/125000)⟩⟩, ⟨.polynomial 124, [21, 76, 77, 36, 47, 63, 34], ⟨14, true, (3847/15625)⟩⟩, ⟨.polynomial 132, [40, 46, 20, 64, 43, 51, 28], ⟨468, false, (310091/1000000)⟩⟩, ⟨.polynomial 98, [50, 70, 51, 35, 72, 40, 41], ⟨689, true, (250013/1000000)⟩⟩, ⟨.polynomial 35, [46, 65, 52, 69, 73, 40, 56], ⟨148, true, (312217/1000000)⟩⟩, ⟨.polynomial 35, [47, 66, 53, 70, 74, 41, 45], ⟨379, true, (35863/250000)⟩⟩, ⟨.polynomial 38, [51, 67, 69, 49, 83, 2, 56], ⟨67, true, (43917/250000)⟩⟩, ⟨.polynomial 127, [80, 68, 78, 46, 29, 3, 60], ⟨467, true, (147401/1000000)⟩⟩]
def state84 : List Endpoint := [⟨467, true, (147401/1000000)⟩, ⟨67, true, (43917/250000)⟩, ⟨379, true, (35863/250000)⟩, ⟨148, true, (312217/1000000)⟩, ⟨689, true, (250013/1000000)⟩, ⟨468, false, (310091/1000000)⟩, ⟨14, true, (3847/15625)⟩, ⟨268, true, (17347/125000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 112, [67, 85, 17], ⟨37, false, (284009/500000)⟩⟩, ⟨.polynomial 40, [26, 2, 38], ⟨37, true, (434529/1000000)⟩⟩, ⟨.polynomial 133, [1, 67, 4], ⟨39, false, (783683/1000000)⟩⟩, ⟨.polynomial 43, [88, 4, 74], ⟨56, true, (90417/250000)⟩⟩, ⟨.polynomial 99, [0, 70, 87], ⟨568, false, (415641/1000000)⟩⟩, ⟨.polynomial 44, [29, 88, 75], ⟨18, true, (351757/1000000)⟩⟩, ⟨.polynomial 45, [7, 89, 48], ⟨78, true, (430237/1000000)⟩⟩, ⟨.polynomial 100, [90, 30, 11], ⟨89, true, (622771/1000000)⟩⟩]
def state85 : List Endpoint := [⟨89, true, (622771/1000000)⟩, ⟨78, true, (430237/1000000)⟩, ⟨18, true, (351757/1000000)⟩, ⟨568, false, (415641/1000000)⟩, ⟨56, true, (90417/250000)⟩, ⟨39, false, (783683/1000000)⟩, ⟨37, true, (434529/1000000)⟩, ⟨37, false, (284009/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 128, [89, 87, 8], ⟨247, true, (333401/1000000)⟩⟩, ⟨.polynomial 134, [89, 17, 27], ⟨125, true, (504299/1000000)⟩⟩, ⟨.polynomial 135, [22, 86, 19], ⟨134, true, (246711/500000)⟩⟩, ⟨.polynomial 105, [33, 85, 29], ⟨145, true, (4291/12500)⟩⟩, ⟨.polynomial 136, [51, 17, 82], ⟨148, false, (9166/15625)⟩⟩, ⟨.polynomial 52, [29, 86, 82], ⟨489, true, (46903/125000)⟩⟩, ⟨.polynomial 53, [32, 85, 50], ⟨156, true, (6056/15625)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (8209/12500)⟩⟩]
def state86 : List Endpoint := [⟨134, false, (8209/12500)⟩, ⟨156, true, (6056/15625)⟩, ⟨489, true, (46903/125000)⟩, ⟨148, false, (9166/15625)⟩, ⟨145, true, (4291/12500)⟩, ⟨134, true, (246711/500000)⟩, ⟨125, true, (504299/1000000)⟩, ⟨247, true, (333401/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨134, false, (8209/12500)⟩, ⟨156, true, (6056/15625)⟩, ⟨489, true, (46903/125000)⟩, ⟨148, false, (9166/15625)⟩, ⟨134, true, (246711/500000)⟩, ⟨125, true, (504299/1000000)⟩, ⟨247, true, (333401/1000000)⟩, ⟨89, true, (622771/1000000)⟩, ⟨78, true, (430237/1000000)⟩, ⟨18, true, (351757/1000000)⟩, ⟨568, false, (415641/1000000)⟩, ⟨56, true, (90417/250000)⟩, ⟨39, false, (783683/1000000)⟩, ⟨37, true, (434529/1000000)⟩, ⟨37, false, (284009/500000)⟩, ⟨67, true, (43917/250000)⟩, ⟨379, true, (35863/250000)⟩, ⟨148, true, (312217/1000000)⟩, ⟨689, true, (250013/1000000)⟩, ⟨14, true, (3847/15625)⟩, ⟨268, true, (17347/125000)⟩, ⟨126, true, (172199/1000000)⟩, ⟨356, true, (4121/20000)⟩, ⟨279, true, (40227/200000)⟩, ⟨38, true, (118489/1000000)⟩, ⟨478, true, (23653/125000)⟩, ⟨357, true, (196817/1000000)⟩, ⟨157, true, (737/6250)⟩, ⟨579, true, (95029/1000000)⟩, ⟨578, true, (103759/500000)⟩, ⟨47, true, (38719/200000)⟩, ⟨69, true, (139879/500000)⟩, ⟨36, true, (146509/1000000)⟩, ⟨345, true, (39701/250000)⟩, ⟨378, true, (89297/500000)⟩, ⟨149, true, (313221/1000000)⟩, ⟨139, true, (205609/500000)⟩, ⟨237, true, (338569/1000000)⟩, ⟨25, true, (27419/62500)⟩, ⟨135, true, (356101/500000)⟩, ⟨249, true, (713121/1000000)⟩, ⟨137, true, (395747/1000000)⟩, ⟨138, true, (152019/500000)⟩, ⟨368, true, (59019/500000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨489, false, (147713685087/250000000000)⟩, ⟨128, false, (144393521883/200000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 47, 49, 50, 51, 54, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 61, [33], ⟨135, false, (210299/250000)⟩⟩, ⟨.polynomial 61, [40], ⟨345, false, (143899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 24, 13, 34, 69, 38, 58], ⟨169, true, (113581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 29, 71, 16, 27, 53], ⟨78, false, (563433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 30, 72, 17, 71, 40, 60], ⟨179, true, (63749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [17, 64, 36, 37, 13, 39, 58], ⟨678, true, (6543/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 0, 72, 21, 76, 43, 71], ⟨236, true, (133533/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [53, 61, 27, 28, 47, 42, 9], ⟨469, true, (189761/500000)⟩⟩]
def state87 : List Endpoint := [⟨469, true, (189761/500000)⟩, ⟨236, true, (133533/1000000)⟩, ⟨678, true, (6543/40000)⟩, ⟨179, true, (63749/500000)⟩, ⟨78, false, (563433/1000000)⟩, ⟨169, true, (113581/500000)⟩, ⟨345, false, (143899/500000)⟩, ⟨135, false, (210299/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [54, 62, 28, 29, 31, 3, 61], ⟨679, true, (2839/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [8, 36, 50, 35, 79, 47, 78], ⟨27, true, (255639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [9, 37, 51, 36, 8, 10], ⟨347, false, (195549/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [56, 64, 68, 36, 30, 20, 78], ⟨17, true, (78921/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 65, 40, 41, 51, 54, 48], ⟨137, true, (198499/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 66, 41, 42, 35, 56, 72], ⟨367, true, (112909/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 67, 42, 43, 15, 68, 11], ⟨167, true, (22287/125000)⟩⟩, ⟨.polynomial 63, [70, 9], ⟨58, true, (30537/40000)⟩⟩]
def state88 : List Endpoint := [⟨58, true, (30537/40000)⟩, ⟨167, true, (22287/125000)⟩, ⟨367, true, (112909/1000000)⟩, ⟨137, true, (198499/500000)⟩, ⟨17, true, (78921/500000)⟩, ⟨347, false, (195549/500000)⟩, ⟨27, true, (255639/1000000)⟩, ⟨679, true, (2839/25000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 65, [2, 71], ⟨135, true, (712759/1000000)⟩⟩, ⟨.polynomial 0, [7, 85, 81], ⟨25, true, (441639/1000000)⟩⟩, ⟨.polynomial 129, [33, 84, 12], ⟨78, true, (432243/1000000)⟩⟩, ⟨.polynomial 72, [12, 82, 5], ⟨237, true, (169721/500000)⟩⟩, ⟨.polynomial 74, [83, 40, 14], ⟨278, true, (395351/1000000)⟩⟩, ⟨.polynomial 78, [81, 80, 18], ⟨139, true, (206581/500000)⟩⟩, ⟨.polynomial 80, [49, 77, 7], ⟨156, true, (12163/31250)⟩⟩, ⟨.polynomial 81, [78, 51, 14], ⟨569, true, (301589/1000000)⟩⟩]
def state89 : List Endpoint := [⟨569, true, (301589/1000000)⟩, ⟨156, true, (12163/31250)⟩, ⟨139, true, (206581/500000)⟩, ⟨278, true, (395351/1000000)⟩, ⟨237, true, (169721/500000)⟩, ⟨78, true, (432243/1000000)⟩, ⟨25, true, (441639/1000000)⟩, ⟨135, true, (712759/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨569, true, (301589/1000000)⟩, ⟨156, true, (12163/31250)⟩, ⟨139, true, (206581/500000)⟩, ⟨278, true, (395351/1000000)⟩, ⟨237, true, (169721/500000)⟩, ⟨78, true, (432243/1000000)⟩, ⟨25, true, (441639/1000000)⟩, ⟨135, true, (712759/1000000)⟩, ⟨58, true, (30537/40000)⟩, ⟨167, true, (22287/125000)⟩, ⟨367, true, (112909/1000000)⟩, ⟨137, true, (198499/500000)⟩, ⟨17, true, (78921/500000)⟩, ⟨347, false, (195549/500000)⟩, ⟨469, true, (189761/500000)⟩, ⟨236, true, (133533/1000000)⟩, ⟨678, true, (6543/40000)⟩, ⟨78, false, (563433/1000000)⟩, ⟨169, true, (113581/500000)⟩, ⟨134, false, (8209/12500)⟩, ⟨148, false, (9166/15625)⟩, ⟨134, true, (246711/500000)⟩, ⟨125, true, (504299/1000000)⟩, ⟨247, true, (333401/1000000)⟩, ⟨89, true, (622771/1000000)⟩, ⟨568, false, (415641/1000000)⟩, ⟨56, true, (90417/250000)⟩, ⟨37, false, (284009/500000)⟩, ⟨379, true, (35863/250000)⟩, ⟨148, true, (312217/1000000)⟩, ⟨689, true, (250013/1000000)⟩, ⟨356, true, (4121/20000)⟩, ⟨38, true, (118489/1000000)⟩, ⟨357, true, (196817/1000000)⟩, ⟨47, true, (38719/200000)⟩, ⟨345, true, (39701/250000)⟩, ⟨138, true, (152019/500000)⟩, ⟨368, true, (59019/500000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨258, false, (402600472589/500000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨27, false, (45929217243/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 24, 27, 28, 29, 30, 31, 34, 35, 38, 40, 41, 42, 46, 48, 50, 54, 57, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 6, [61, 8, 6, 32, 43], ⟨28, true, (71883/500000)⟩⟩, ⟨.polynomial 10, [36, 37, 54, 8, 20], ⟨358, true, (21807/125000)⟩⟩, ⟨.polynomial 12, [56, 38, 55, 13, 21], ⟨378, true, (449/2500)⟩⟩, ⟨.polynomial 86, [29, 40, 61, 34, 28], ⟨36, true, (74407/500000)⟩⟩, ⟨.polynomial 87, [30, 50, 62, 5, 29], ⟨16, true, (16801/100000)⟩⟩, ⟨.polynomial 121, [31, 35, 63, 5, 30], ⟨69, true, (71257/250000)⟩⟩, ⟨.polynomial 90, [40, 62, 66, 29, 50], ⟨457, true, (66693/500000)⟩⟩, ⟨.polynomial 109, [67, 10, 12, 63, 51], ⟨578, true, (209469/1000000)⟩⟩]
def state90 : List Endpoint := [⟨578, true, (209469/1000000)⟩, ⟨457, true, (66693/500000)⟩, ⟨69, true, (71257/250000)⟩, ⟨16, true, (16801/100000)⟩, ⟨36, true, (74407/500000)⟩, ⟨378, true, (449/2500)⟩, ⟨358, true, (21807/125000)⟩, ⟨28, true, (71883/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 115, [68, 19, 20, 41, 35], ⟨157, true, (119691/1000000)⟩⟩, ⟨.polynomial 116, [13, 0, 65, 20, 48], ⟨357, true, (198921/1000000)⟩⟩, ⟨.polynomial 140, [0, 59, 38, 3, 23], ⟨579, true, (48113/500000)⟩⟩, ⟨.polynomial 141, [22, 60, 39, 61, 24], ⟨179, true, (64257/500000)⟩⟩, ⟨.polynomial 117, [11, 10, 20, 69, 52], ⟨38, true, (119323/1000000)⟩⟩, ⟨.polynomial 138, [35, 23, 4, 28, 69, 65, 52], ⟨356, true, (5231/25000)⟩⟩, ⟨.polynomial 98, [43, 65, 50, 28, 67, 32, 33], ⟨689, true, (31511/125000)⟩⟩, ⟨.polynomial 35, [36, 60, 51, 64, 68, 3, 35], ⟨379, true, (73399/500000)⟩⟩]
def state91 : List Endpoint := [⟨379, true, (73399/500000)⟩, ⟨689, true, (31511/125000)⟩, ⟨356, true, (5231/25000)⟩, ⟨38, true, (119323/1000000)⟩, ⟨179, true, (64257/500000)⟩, ⟨579, true, (48113/500000)⟩, ⟨357, true, (198921/1000000)⟩, ⟨157, true, (119691/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨379, true, (73399/500000)⟩, ⟨689, true, (31511/125000)⟩, ⟨356, true, (5231/25000)⟩, ⟨38, true, (119323/1000000)⟩, ⟨579, true, (48113/500000)⟩, ⟨357, true, (198921/1000000)⟩, ⟨157, true, (119691/1000000)⟩, ⟨578, true, (209469/1000000)⟩, ⟨457, true, (66693/500000)⟩, ⟨69, true, (71257/250000)⟩, ⟨16, true, (16801/100000)⟩, ⟨36, true, (74407/500000)⟩, ⟨378, true, (449/2500)⟩, ⟨139, true, (206581/500000)⟩, ⟨237, true, (169721/500000)⟩, ⟨167, true, (22287/125000)⟩, ⟨367, true, (112909/1000000)⟩, ⟨137, true, (198499/500000)⟩, ⟨678, true, (6543/40000)⟩, ⟨78, false, (563433/1000000)⟩, ⟨89, true, (622771/1000000)⟩, ⟨56, true, (90417/250000)⟩, ⟨138, true, (152019/500000)⟩, ⟨368, true, (59019/500000)⟩, ⟨589, false, (64759530131/100000000000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨79, false, (179558199947/500000000000)⟩, ⟨58, false, (870309/1000000)⟩, ⟨35, false, (171567/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (66625335843/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 20, 25, 26, 27, 32, 33, 40, 42, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 38, [21, 29, 31, 20, 44, 1, 24], ⟨67, true, (7103/40000)⟩⟩, ⟨.polynomial 112, [29, 45, 6], ⟨37, false, (282957/500000)⟩⟩, ⟨.polynomial 40, [13, 1, 18], ⟨37, true, (219649/500000)⟩⟩, ⟨.polynomial 133, [1, 29, 3], ⟨39, false, (778233/1000000)⟩⟩, ⟨.polynomial 43, [48, 3, 35], ⟨56, true, (14543/40000)⟩⟩, ⟨.polynomial 99, [0, 32, 47], ⟨568, false, (206867/500000)⟩⟩, ⟨.polynomial 44, [16, 48, 36], ⟨18, true, (35401/100000)⟩⟩, ⟨.polynomial 45, [6, 49, 25], ⟨78, true, (8683/20000)⟩⟩]
def state92 : List Endpoint := [⟨78, true, (8683/20000)⟩, ⟨18, true, (35401/100000)⟩, ⟨568, false, (206867/500000)⟩, ⟨56, true, (14543/40000)⟩, ⟨39, false, (778233/1000000)⟩, ⟨37, true, (219649/500000)⟩, ⟨37, false, (282957/500000)⟩, ⟨67, true, (7103/40000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 120, [46, 8, 41], ⟨349, true, (506299/1000000)⟩⟩, ⟨.polynomial 142, [14, 26, 15], ⟨135, true, (71561/100000)⟩⟩, ⟨.polynomial 105, [18, 44, 16], ⟨145, true, (346077/1000000)⟩⟩, ⟨.polynomial 53, [17, 42, 26], ⟨156, true, (390987/1000000)⟩⟩, ⟨.polynomial 143, [5, 31], ⟨17, true, (159033/1000000)⟩⟩, ⟨.polynomial 60, [2], ⟨134, false, (653923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [42, 16, 9, 25, 57, 27, 46], ⟨169, true, (228693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 20, 59, 12, 18, 42], ⟨78, false, (70151/125000)⟩⟩]
def state93 : List Endpoint := [⟨78, false, (70151/125000)⟩, ⟨169, true, (228693/1000000)⟩, ⟨134, false, (653923/1000000)⟩, ⟨17, true, (159033/1000000)⟩, ⟨156, true, (390987/1000000)⟩, ⟨145, true, (346077/1000000)⟩, ⟨135, true, (71561/100000)⟩, ⟨349, true, (506299/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [12, 51, 25, 27, 8, 28, 45], ⟨678, true, (33097/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 0, 59, 16, 62, 31, 58], ⟨236, true, (66919/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 47, 22, 25, 8, 40, 31], ⟨137, true, (398439/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 48, 23, 26, 21, 42, 54], ⟨367, true, (113413/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [44, 49, 24, 27, 8, 50, 5], ⟨167, true, (44921/250000)⟩⟩, ⟨.polynomial 72, [3, 60, 1], ⟨237, true, (340251/1000000)⟩⟩, ⟨.polynomial 78, [58, 57, 7], ⟨139, true, (414693/1000000)⟩⟩, ⟨.polynomial 80, [29, 54, 2], ⟨156, true, (3139/8000)⟩⟩]
def state94 : List Endpoint := [⟨156, true, (3139/8000)⟩, ⟨139, true, (414693/1000000)⟩, ⟨237, true, (340251/1000000)⟩, ⟨167, true, (44921/250000)⟩, ⟨367, true, (113413/1000000)⟩, ⟨137, true, (398439/1000000)⟩, ⟨236, true, (66919/500000)⟩, ⟨678, true, (33097/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨156, true, (3139/8000)⟩, ⟨139, true, (414693/1000000)⟩, ⟨237, true, (340251/1000000)⟩, ⟨137, true, (398439/1000000)⟩, ⟨134, false, (653923/1000000)⟩, ⟨17, true, (159033/1000000)⟩, ⟨349, true, (506299/1000000)⟩, ⟨568, false, (206867/500000)⟩, ⟨56, true, (14543/40000)⟩, ⟨37, false, (282957/500000)⟩, ⟨357, true, (198921/1000000)⟩, ⟨138, true, (152019/500000)⟩, ⟨127, false, (97461529861/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 5, 10, 11, 15, 18, 19, 22, 29, 46, 49, 53, 54, 57, 61, 64, 66, 67, 68] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 13, [16, 1, 6, 11, 4], ⟨389, true, (147189/500000)⟩⟩, ⟨.polynomial 87, [9, 15, 19, 1, 8], ⟨16, true, (42481/250000)⟩⟩, ⟨.polynomial 115, [22, 5, 7, 12, 11], ⟨157, true, (60689/500000)⟩⟩, ⟨.polynomial 116, [5, 0, 20, 6, 15], ⟨357, true, (100493/500000)⟩⟩, ⟨.polynomial 44, [2, 22, 18], ⟨18, true, (88981/250000)⟩⟩]
def state95 : List Endpoint := [⟨18, true, (88981/250000)⟩, ⟨357, true, (100493/500000)⟩, ⟨157, true, (60689/500000)⟩, ⟨16, true, (42481/250000)⟩, ⟨389, true, (147189/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor1 : Polynomial := [(1,[5]),(-1,[3])]
def factor2 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-88981/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-340251/1000000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-100493/500000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-414693/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-147189/500000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[0]), ((-129691/1000000),[])]
def factor13 : Polynomial := [(-1,[4]), ((171567/200000),[])]
def factor14 : Polynomial := [(-1,[0]), ((224939/500000),[])]
def factor15 : Polynomial := [(1,[4]), ((-548007/1000000),[])]
def factor16 : Polynomial := [(-1,[1]), ((434187/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), ((195029/250000),[])]
def factor18 : Polynomial := [(-1,[8]), ((498021/1000000),[])]
def factor19 : Polynomial := [(-1,[10]), (1,[])]
def factor20 : Polynomial := [(1,[12]), ((-28433/200000),[])]
def factor21 : Polynomial := [(-1,[2]), ((171567/200000),[])]
def factor22 : Polynomial := [(-1,[5]), ((783859/1000000),[])]
def factor23 : Polynomial := [(1,[11]), ((-129691/1000000),[])]
def factor24 : Polynomial := [(1,[2]), ((-582687/1000000),[])]
def factor25 : Polynomial := [(-1,[13]), (1,[])]
def factor26 : Polynomial := [(1,[3]), ((-482883/1000000),[])]
def factor27 : Polynomial := [(1,[5]), ((-482883/1000000),[])]
def factor28 : Polynomial := [(-1,[11]), ((34851/100000),[])]
def factor29 : Polynomial := [(1,[9]), ((-326217/500000),[])]
def factor30 : Polynomial := [(1,[13]), ((-51623/62500),[])]
def factor31 : Polynomial := [(-1,[12]), ((79157/250000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31], [(60,[12, 13]), (40,[14, 15]), (67,[16, 17]), (89,[14, 18]), (21,[14, 19]), (18,[12, 20]), (39,[21, 22]), (27,[21, 23]), (12,[24, 25]), (11,[26, 20]), (33,[13, 17]), (21,[27, 19]), (57,[22, 20]), (78,[18, 28]), (78,[29, 19]), (67,[18, 30]), (67,[29, 20]), (52,[19, 25]), (51,[23, 31]), (1,[28, 20]), (11,[0, 18]), (4,[1]), (100,[2]), (21,[3]), (18,[4]), (15,[5]), (52,[6]), (15,[7]), (39,[8]), (27,[9]), (11,[10]), (78,[11])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (88981/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((88981/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (340251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((340251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (100493/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((100493/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (414693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((414693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (147189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((147189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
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
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (129691/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (171567/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (224939/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (548007/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (434187/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (195029/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (498021/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (28433/200000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (171567/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (783859/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (129691/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (582687/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (482883/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (482883/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (34851/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (326217/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (51623/62500) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (79157/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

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
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  exact weighted_false p hbox hs hstate95


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(498021/1000000),true⟩)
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
  have hbox := BoundsRpmmmmpmmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpml
