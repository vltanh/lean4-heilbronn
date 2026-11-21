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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmpm

/-! The scalar contradiction of the BC/FS route Rppmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmmmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (6,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-442239527/2500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7896394745593/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((20714972463/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-272524439/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1609419764179/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6552319038269/86281250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-132100533/2000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((59299660335633/1380500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-92980001443/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((16094284208899/25100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (431691/1000000)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨25, false, (41768214389971/62750000000000)⟩, ⟨24, false, (40895905389971/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (59102886117/250000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (69039146/196878125)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (143254180191/250000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨39, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (12441898589133/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((12441898589133/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (81589599/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((81589599/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (431691/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((431691/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10425661011/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10425661011/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25786709301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25786709301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41768214389971/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41768214389971/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (40895905389971/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((40895905389971/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (59102886117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-59102886117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (69039146/196878125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-69039146/196878125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (143254180191/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-143254180191/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5713790699/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5713790699/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (568309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-568309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11242012329/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11242012329/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (696336291/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-696336291/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 5 6 8
def clause : Clause := [[(-1,[356, 248]), (1,[568, 234]), (-1,[368, 245]), (-1,[358, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(-1,[367, 248]), (1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(1,[47, 578]), (-1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(-1,[14, 367]), (-1,[147, 36]), (1,[17, 346]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 0 5 1 7
def clause : Clause := [[(-1,[15, 367]), (-1,[157, 36]), (1,[17, 356]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(-1,[37, 149]), (-1,[379, 14]), (1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (7,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [[(-1,[234, 457]), (1,[245, 347]), (-1,[247, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 6 5 1 7 9
def clause : Clause := [[(-1,[157, 369]), (1,[179, 356]), (-1,[579, 136]), (-1,[159, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(-1,[235, 457]), (1,[245, 357]), (-1,[257, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(-1,[26, 146]), (1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(1,[356, 689]), (-1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(-1,[26, 389]), (1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 0 4 1 6
def clause : Clause := [[(1,[14, 567]), (-1,[146, 57]), (-1,[16, 457]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,3,1,9)
def clause : Clause := [[(-1,[123]), (1,[129]), (1,[239]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    signed_clause hs C97.terms (by
      have h := p.upper_area.1
      norm_num [C97.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 61, 55], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [6, 44, 33], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [51, 40, 33], ⟨349, true, (422411/1000000)⟩⟩, ⟨.polynomial 3, [84, 71, 81, 77, 26], ⟨13, true, (118383/1000000)⟩⟩, ⟨.polynomial 4, [85, 60, 82, 66, 28], ⟨123, true, (6079/50000)⟩⟩, ⟨.polynomial 5, [55, 46, 54, 49, 6], ⟨346, true, (1091/6250)⟩⟩, ⟨.polynomial 6, [54, 45, 3, 46, 5], ⟨389, true, (101127/1000000)⟩⟩, ⟨.polynomial 7, [54, 48, 53, 51, 8], ⟨356, true, (147653/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (147653/1000000)⟩, ⟨389, true, (101127/1000000)⟩, ⟨346, true, (1091/6250)⟩, ⟨123, true, (6079/50000)⟩, ⟨13, true, (118383/1000000)⟩, ⟨349, true, (422411/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 42, 56, 45, 14], ⟨148, true, (44029/250000)⟩⟩, ⟨.polynomial 9, [4, 41, 65, 52, 14], ⟨127, true, (195299/1000000)⟩⟩, ⟨.polynomial 10, [57, 42, 53, 47, 15], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [61, 41, 53, 48, 14], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [6, 91, 67, 86, 73, 82, 25], ⟨56, true, (38209/250000)⟩⟩, ⟨.polynomial 13, [69, 80, 45, 92, 3, 83, 28], ⟨247, true, (159563/1000000)⟩⟩, ⟨.polynomial 14, [64, 81, 46, 88, 57, 84, 29], ⟨347, true, (31819/125000)⟩⟩, ⟨.polynomial 14, [65, 82, 47, 89, 58, 85, 13], ⟨15, true, (333009/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (333009/1000000)⟩, ⟨347, true, (31819/125000)⟩, ⟨247, true, (159563/1000000)⟩, ⟨56, true, (38209/250000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (195299/1000000)⟩, ⟨148, true, (44029/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 70, 56, 73, 61, 71, 29], ⟨568, true, (99123/1000000)⟩⟩, ⟨.polynomial 16, [61, 3, 58, 73, 60, 72, 30], ⟨167, true, (142543/1000000)⟩⟩, ⟨.polynomial 17, [62, 71, 57, 74, 60, 73, 31], ⟨169, true, (2648/15625)⟩⟩, ⟨.polynomial 18, [69, 96, 88, 80, 15, 74, 41], ⟨126, true, (30997/250000)⟩⟩, ⟨.polynomial 19, [90, 63, 55, 16, 87, 70, 23], ⟨47, true, (28787/200000)⟩⟩, ⟨.polynomial 20, [78, 65, 57, 16, 76, 68, 26], ⟨256, true, (104307/1000000)⟩⟩, ⟨.polynomial 21, [6, 60, 11, 93, 89, 64, 24], ⟨17, true, (58719/500000)⟩⟩, ⟨.polynomial 22, [78, 16, 75, 20, 77, 62, 32], ⟨468, true, (99119/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (99119/1000000)⟩, ⟨17, true, (58719/500000)⟩, ⟨256, true, (104307/1000000)⟩, ⟨47, true, (28787/200000)⟩, ⟨126, true, (30997/250000)⟩, ⟨169, true, (2648/15625)⟩, ⟨167, true, (142543/1000000)⟩, ⟨568, true, (99123/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [98, 56, 91, 74, 96, 61, 41], ⟨357, true, (201667/1000000)⟩⟩, ⟨.polynomial 24, [92, 16, 88, 62, 91, 57, 42], ⟨578, true, (25493/250000)⟩⟩, ⟨.polynomial 25, [86, 14, 64, 82, 84, 58, 31], ⟨279, true, (31589/250000)⟩⟩, ⟨.polynomial 26, [108, 63, 101, 82, 106, 21, 39], ⟨46, true, (123043/1000000)⟩⟩, ⟨.polynomial 27, [108, 17, 84, 95, 106, 63, 45], ⟨257, true, (21757/200000)⟩⟩, ⟨.polynomial 28, [80, 11, 66, 70, 79, 58, 32], ⟨467, true, (53413/500000)⟩⟩, ⟨.polynomial 29, [104, 57, 14, 68, 26, 58, 33], ⟨79, true, (54097/500000)⟩⟩, ⟨.polynomial 30, [3, 95, 7], ⟨48, true, (157581/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (157581/500000)⟩, ⟨79, true, (54097/500000)⟩, ⟨467, true, (53413/500000)⟩, ⟨257, true, (21757/200000)⟩, ⟨46, true, (123043/1000000)⟩, ⟨279, true, (31589/250000)⟩, ⟨578, true, (25493/250000)⟩, ⟨357, true, (201667/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [19, 96, 15], ⟨58, true, (344959/1000000)⟩⟩, ⟨.polynomial 32, [94, 88, 27], ⟨234, true, (4507/12500)⟩⟩, ⟨.polynomial 33, [89, 86, 10], ⟨248, true, (285119/1000000)⟩⟩, ⟨.polynomial 34, [20, 73, 66], ⟨349, true, (55069/125000)⟩⟩, ⟨.polynomial 35, [11, 74, 64], ⟨359, true, (387667/1000000)⟩⟩, ⟨.polynomial 36, [81, 78, 19], ⟨137, true, (328543/1000000)⟩⟩, ⟨.polynomial 37, [82, 77, 19], ⟨139, true, (22217/62500)⟩⟩, ⟨.polynomial 38, [71, 9, 21], ⟨146, true, (342369/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (342369/1000000)⟩, ⟨139, true, (22217/62500)⟩, ⟨137, true, (328543/1000000)⟩, ⟨359, true, (387667/1000000)⟩, ⟨349, true, (55069/125000)⟩, ⟨248, true, (285119/1000000)⟩, ⟨234, true, (4507/12500)⟩, ⟨58, true, (344959/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (342369/1000000)⟩, ⟨139, true, (22217/62500)⟩, ⟨137, true, (328543/1000000)⟩, ⟨359, true, (387667/1000000)⟩, ⟨349, true, (55069/125000)⟩, ⟨248, true, (285119/1000000)⟩, ⟨234, true, (4507/12500)⟩, ⟨58, true, (344959/1000000)⟩, ⟨48, true, (157581/500000)⟩, ⟨79, true, (54097/500000)⟩, ⟨257, true, (21757/200000)⟩, ⟨46, true, (123043/1000000)⟩, ⟨279, true, (31589/250000)⟩, ⟨578, true, (25493/250000)⟩, ⟨357, true, (201667/1000000)⟩, ⟨17, true, (58719/500000)⟩, ⟨256, true, (104307/1000000)⟩, ⟨47, true, (28787/200000)⟩, ⟨126, true, (30997/250000)⟩, ⟨167, true, (142543/1000000)⟩, ⟨15, true, (333009/1000000)⟩, ⟨347, true, (31819/125000)⟩, ⟨56, true, (38209/250000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (195299/1000000)⟩, ⟨148, true, (44029/250000)⟩, ⟨356, true, (147653/1000000)⟩, ⟨346, true, (1091/6250)⟩, ⟨148, false, (189/251)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (143254180191/250000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 27, 29, 30, 31, 32, 34, 40, 41, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 84, 85, 87, 88, 90, 91, 92, 95, 96, 97, 99, 104, 105, 107, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [23, 51, 19], ⟨156, true, (348493/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨123, true, (4507/12500)⟩⟩, ⟨.polynomial 41, [22], ⟨13, true, (333009/1000000)⟩⟩, ⟨.polynomial 42, [68], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 30, 26, 83, 12, 70, 60], ⟨468, true, (5217/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [49, 67, 80, 84, 82, 73, 62], ⟨456, true, (27523/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 68, 81, 85, 13, 70, 19], ⟨568, true, (130513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 2, 81, 18, 94, 13, 80], ⟨236, true, (25209/200000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (25209/200000)⟩, ⟨568, true, (130513/1000000)⟩, ⟨456, true, (27523/250000)⟩, ⟨468, true, (5217/40000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (333009/1000000)⟩, ⟨123, true, (4507/12500)⟩, ⟨156, true, (348493/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 31, 23, 84, 94, 80, 79], ⟨247, true, (226231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 32, 24, 85, 92, 25, 27], ⟨267, true, (49689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 33, 25, 86, 21, 4, 10], ⟨467, true, (72519/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 34, 26, 87, 19, 67, 36], ⟨478, true, (35683/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 39, 82, 4, 97, 92, 89], ⟨56, true, (233941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 40, 83, 5, 95, 91, 30], ⟨67, true, (128937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 41, 84, 6, 24, 28, 71], ⟨567, true, (112487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [51, 77, 5, 7, 20, 81, 3], ⟨468, true, (13391/100000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (13391/100000)⟩, ⟨567, true, (112487/1000000)⟩, ⟨67, true, (128937/1000000)⟩, ⟨56, true, (233941/1000000)⟩, ⟨478, true, (35683/250000)⟩, ⟨467, true, (72519/500000)⟩, ⟨267, true, (49689/500000)⟩, ⟨247, true, (226231/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [50, 70, 40, 7, 54, 53], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [49, 71, 19, 38, 49], ⟨347, false, (56869/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 72, 20, 39, 83, 76], ⟨157, true, (119931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 73, 21, 40, 22, 74, 71], ⟨579, true, (24853/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [50, 19, 83, 46, 107, 105, 104], ⟨26, true, (20413/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [51, 2, 23, 35, 108, 106, 105], ⟨27, true, (62513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [52, 3, 24, 36, 102, 19], ⟨37, true, (289643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [53, 4, 25, 37, 20, 43], ⟨17, true, (17039/100000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (17039/100000)⟩, ⟨37, true, (289643/1000000)⟩, ⟨27, true, (62513/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨579, true, (24853/200000)⟩, ⟨157, true, (119931/1000000)⟩, ⟨347, false, (56869/125000)⟩, ⟨237, false, (294981/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [53, 43, 86, 87, 21, 1], ⟨36, true, (116819/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [54, 44, 87, 88, 92, 46], ⟨346, true, (177963/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [55, 45, 88, 89, 91, 40], ⟨356, true, (168041/1000000)⟩⟩, ⟨.polynomial 43, [2, 13, 89], ⟨37, true, (84689/250000)⟩⟩, ⟨.polynomial 44, [104, 4, 9], ⟨15, true, (383321/1000000)⟩⟩, ⟨.polynomial 45, [16, 103, 22], ⟨58, true, (228727/500000)⟩⟩, ⟨.polynomial 46, [106, 39, 10], ⟨59, true, (325459/1000000)⟩⟩, ⟨.polynomial 47, [17, 105, 80], ⟨78, true, (314937/1000000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (314937/1000000)⟩, ⟨59, true, (325459/1000000)⟩, ⟨58, true, (228727/500000)⟩, ⟨15, true, (383321/1000000)⟩, ⟨37, true, (84689/250000)⟩, ⟨356, true, (168041/1000000)⟩, ⟨346, true, (177963/1000000)⟩, ⟨36, true, (116819/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨78, true, (314937/1000000)⟩, ⟨59, true, (325459/1000000)⟩, ⟨58, true, (228727/500000)⟩, ⟨15, true, (383321/1000000)⟩, ⟨37, true, (84689/250000)⟩, ⟨356, true, (168041/1000000)⟩, ⟨346, true, (177963/1000000)⟩, ⟨27, true, (62513/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨579, true, (24853/200000)⟩, ⟨157, true, (119931/1000000)⟩, ⟨347, false, (56869/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨468, true, (13391/100000)⟩, ⟨567, true, (112487/1000000)⟩, ⟨56, true, (233941/1000000)⟩, ⟨467, true, (72519/500000)⟩, ⟨267, true, (49689/500000)⟩, ⟨247, true, (226231/1000000)⟩, ⟨236, true, (25209/200000)⟩, ⟨456, true, (27523/250000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (333009/1000000)⟩, ⟨123, true, (4507/12500)⟩, ⟨139, true, (22217/62500)⟩, ⟨137, true, (328543/1000000)⟩, ⟨349, true, (55069/125000)⟩, ⟨257, true, (21757/200000)⟩, ⟨279, true, (31589/250000)⟩, ⟨357, true, (201667/1000000)⟩, ⟨167, true, (142543/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (143254180191/250000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 28, 29, 30, 33, 34, 36, 42, 44, 46, 51, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 112, 113, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [19, 69, 6], ⟨234, true, (24813/62500)⟩⟩, ⟨.polynomial 48, [20, 18, 63], ⟨237, true, (318423/1000000)⟩⟩, ⟨.polynomial 49, [71, 70, 15], ⟨248, true, (31991/100000)⟩⟩, ⟨.polynomial 50, [21, 31, 56], ⟨249, true, (445587/1000000)⟩⟩, ⟨.polynomial 51, [31, 32, 13], ⟨259, true, (179703/500000)⟩⟩, ⟨.polynomial 52, [34, 64, 14], ⟨359, true, (104733/250000)⟩⟩, ⟨.polynomial 53, [60, 22, 36], ⟨146, true, (380581/1000000)⟩⟩, ⟨.polynomial 54, [21, 16, 56], ⟨569, true, (41219/125000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (41219/125000)⟩, ⟨146, true, (380581/1000000)⟩, ⟨359, true, (104733/250000)⟩, ⟨259, true, (179703/500000)⟩, ⟨249, true, (445587/1000000)⟩, ⟨248, true, (31991/100000)⟩, ⟨237, true, (318423/1000000)⟩, ⟨234, true, (24813/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [84, 32, 30, 2, 41], ⟨39, true, (7793/20000)⟩⟩, ⟨.polynomial 56, [31, 71, 13, 72, 41], ⟨36, true, (126033/1000000)⟩⟩, ⟨.polynomial 57, [33, 75, 82, 76, 49], ⟨138, true, (148599/1000000)⟩⟩, ⟨.polynomial 58, [34, 73, 9, 74, 43], ⟨236, true, (31847/250000)⟩⟩, ⟨.polynomial 59, [79, 1, 77, 76, 47], ⟨358, true, (3783/40000)⟩⟩, ⟨.polynomial 8, [79, 69, 78, 71, 34], ⟨148, true, (248457/1000000)⟩⟩, ⟨.polynomial 60, [36, 24, 17, 39, 47], ⟨17, true, (2957/15625)⟩⟩, ⟨.polynomial 61, [38, 8, 85, 78, 50], ⟨126, true, (217357/1000000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (217357/1000000)⟩, ⟨17, true, (2957/15625)⟩, ⟨148, true, (248457/1000000)⟩, ⟨358, true, (3783/40000)⟩, ⟨236, true, (31847/250000)⟩, ⟨138, true, (148599/1000000)⟩, ⟨36, true, (126033/1000000)⟩, ⟨39, true, (7793/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [82, 90, 70, 92, 41, 91, 57], ⟨347, true, (33521/125000)⟩⟩, ⟨.polynomial 14, [83, 91, 71, 93, 42, 92, 28], ⟨15, true, (194513/500000)⟩⟩, ⟨.polynomial 16, [81, 36, 80, 88, 43, 87, 57], ⟨167, true, (79459/500000)⟩⟩, ⟨.polynomial 17, [82, 15, 79, 89, 43, 88, 58], ⟨169, true, (96811/500000)⟩⟩, ⟨.polynomial 19, [95, 45, 77, 42, 94, 86, 53], ⟨47, true, (176961/1000000)⟩⟩, ⟨.polynomial 62, [36, 46, 35, 43, 95, 84, 54], ⟨67, true, (28059/200000)⟩⟩, ⟨.polynomial 63, [37, 46, 14, 44, 23, 85, 55], ⟨69, true, (254693/1000000)⟩⟩, ⟨.polynomial 20, [94, 86, 43, 46, 92, 87, 58], ⟨256, true, (27339/200000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (27339/200000)⟩, ⟨69, true, (254693/1000000)⟩, ⟨67, true, (28059/200000)⟩, ⟨47, true, (176961/1000000)⟩, ⟨169, true, (96811/500000)⟩, ⟨167, true, (79459/500000)⟩, ⟨15, true, (194513/500000)⟩, ⟨347, true, (33521/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [93, 49, 40, 47, 42, 87, 59], ⟨267, true, (118527/1000000)⟩⟩, ⟨.polynomial 65, [1, 49, 17, 48, 20, 88, 58], ⟨269, true, (229221/1000000)⟩⟩, ⟨.polynomial 66, [96, 88, 80, 14, 44, 89, 62], ⟨346, true, (181811/1000000)⟩⟩, ⟨.polynomial 67, [107, 87, 96, 18, 35, 53, 64], ⟨46, true, (129681/1000000)⟩⟩, ⟨.polynomial 68, [107, 82, 102, 98, 35, 86, 71], ⟨257, true, (56659/500000)⟩⟩, ⟨.polynomial 23, [105, 83, 103, 95, 33, 87, 72], ⟨357, true, (52867/250000)⟩⟩, ⟨.polynomial 24, [104, 16, 30, 88, 32, 84, 73], ⟨578, true, (138841/1000000)⟩⟩, ⟨.polynomial 69, [83, 14, 55, 88, 25, 85, 64], ⟨479, true, (110621/1000000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (110621/1000000)⟩, ⟨578, true, (138841/1000000)⟩, ⟨357, true, (52867/250000)⟩, ⟨257, true, (56659/500000)⟩, ⟨46, true, (129681/1000000)⟩, ⟨346, true, (181811/1000000)⟩, ⟨269, true, (229221/1000000)⟩, ⟨267, true, (118527/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [108, 83, 14, 91, 54, 41, 65], ⟨79, true, (148789/1000000)⟩⟩, ⟨.polynomial 70, [32, 84, 103, 92, 56, 1, 68], ⟨279, true, (148429/1000000)⟩⟩, ⟨.polynomial 71, [24, 12, 96], ⟨37, true, (11229/31250)⟩⟩, ⟨.polynomial 72, [14, 20, 89], ⟨14, true, (459209/1000000)⟩⟩, ⟨.polynomial 30, [8, 109, 49], ⟨48, true, (356591/1000000)⟩⟩, ⟨.polynomial 73, [111, 22, 47], ⟨15, true, (402179/1000000)⟩⟩, ⟨.polynomial 32, [26, 107, 11], ⟨234, true, (402199/1000000)⟩⟩, ⟨.polynomial 74, [27, 14, 101], ⟨237, true, (67783/200000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (67783/200000)⟩, ⟨234, true, (402199/1000000)⟩, ⟨15, true, (402179/1000000)⟩, ⟨48, true, (356591/1000000)⟩, ⟨14, true, (459209/1000000)⟩, ⟨37, true, (11229/31250)⟩, ⟨279, true, (148429/1000000)⟩, ⟨79, true, (148789/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨237, true, (67783/200000)⟩, ⟨234, true, (402199/1000000)⟩, ⟨15, true, (402179/1000000)⟩, ⟨48, true, (356591/1000000)⟩, ⟨14, true, (459209/1000000)⟩, ⟨37, true, (11229/31250)⟩, ⟨279, true, (148429/1000000)⟩, ⟨79, true, (148789/1000000)⟩, ⟨479, true, (110621/1000000)⟩, ⟨578, true, (138841/1000000)⟩, ⟨357, true, (52867/250000)⟩, ⟨257, true, (56659/500000)⟩, ⟨46, true, (129681/1000000)⟩, ⟨346, true, (181811/1000000)⟩, ⟨269, true, (229221/1000000)⟩, ⟨256, true, (27339/200000)⟩, ⟨69, true, (254693/1000000)⟩, ⟨67, true, (28059/200000)⟩, ⟨47, true, (176961/1000000)⟩, ⟨169, true, (96811/500000)⟩, ⟨167, true, (79459/500000)⟩, ⟨347, true, (33521/125000)⟩, ⟨126, true, (217357/1000000)⟩, ⟨17, true, (2957/15625)⟩, ⟨148, true, (248457/1000000)⟩, ⟨358, true, (3783/40000)⟩, ⟨138, true, (148599/1000000)⟩, ⟨36, true, (126033/1000000)⟩, ⟨569, true, (41219/125000)⟩, ⟨248, true, (31991/100000)⟩, ⟨58, true, (228727/500000)⟩, ⟨356, true, (168041/1000000)⟩, ⟨27, true, (62513/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨157, true, (119931/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨56, true, (233941/1000000)⟩, ⟨467, true, (72519/500000)⟩, ⟨345, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (143254180191/250000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 32, 37, 42, 45, 47, 48, 50, 52, 55, 56, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [21, 66, 8], ⟨349, true, (471789/1000000)⟩⟩, ⟨.polynomial 36, [71, 70, 21], ⟨137, true, (172459/500000)⟩⟩, ⟨.polynomial 37, [72, 69, 21], ⟨139, true, (189811/500000)⟩⟩, ⟨.polynomial 38, [64, 40, 23], ⟨146, true, (99239/250000)⟩⟩, ⟨.polynomial 40, [5], ⟨123, true, (402199/1000000)⟩⟩, ⟨.polynomial 41, [7], ⟨13, true, (402179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 37, 42, 33, 9, 78, 69], ⟨468, true, (28707/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [60, 76, 24, 34, 37, 32, 16], ⟨568, true, (155369/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (155369/1000000)⟩, ⟨468, true, (28707/200000)⟩, ⟨13, true, (402179/1000000)⟩, ⟨123, true, (402199/1000000)⟩, ⟨146, true, (99239/250000)⟩, ⟨139, true, (189811/500000)⟩, ⟨137, true, (172459/500000)⟩, ⟨349, true, (471789/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [60, 75, 24, 35, 89, 81, 70], ⟨456, true, (28081/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [59, 2, 88, 21, 96, 10, 87], ⟨236, true, (32797/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 44, 33, 90, 96, 87, 86], ⟨247, true, (22633/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 45, 34, 91, 44, 26, 33], ⟨267, true, (1603/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 46, 35, 92, 24, 3, 8], ⟨467, true, (31117/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 47, 36, 93, 16, 76, 37], ⟨478, true, (40701/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 27, 89, 4, 99, 96, 95], ⟨56, true, (233963/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 28, 90, 5, 47, 20, 33], ⟨67, true, (33673/200000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (33673/200000)⟩, ⟨56, true, (233963/1000000)⟩, ⟨478, true, (40701/250000)⟩, ⟨467, true, (31117/200000)⟩, ⟨267, true, (1603/12500)⟩, ⟨247, true, (22633/100000)⟩, ⟨236, true, (32797/250000)⟩, ⟨456, true, (28081/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 29, 91, 6, 27, 26, 80], ⟨567, true, (11529/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [52, 86, 5, 7, 46, 89, 3], ⟨468, true, (144291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 79, 16, 39, 12, 22], ⟨17, true, (11169/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 80, 17, 40, 14, 95], ⟨127, true, (33521/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [63, 81, 18, 41, 63], ⟨147, false, (263409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [64, 82, 19, 42, 92, 86], ⟨157, true, (61119/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 0, 20, 32, 109, 107, 106], ⟨27, true, (126623/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [63, 43, 92, 93, 17, 28], ⟨36, true, (14287/100000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (14287/100000)⟩, ⟨27, true, (126623/1000000)⟩, ⟨157, true, (61119/500000)⟩, ⟨147, false, (263409/1000000)⟩, ⟨127, true, (33521/125000)⟩, ⟨17, true, (11169/50000)⟩, ⟨468, true, (144291/1000000)⟩, ⟨567, true, (11529/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [64, 44, 93, 94, 19, 24], ⟨236, true, (34761/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [65, 45, 94, 95, 68, 4], ⟨146, false, (298513/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 46, 13, 87, 98, 52, 94], ⟨378, true, (107489/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 47, 14, 88, 89, 87, 55], ⟨579, true, (129879/1000000)⟩⟩, ⟨.polynomial 43, [4, 12, 97], ⟨37, true, (80847/200000)⟩⟩, ⟨.polynomial 75, [5, 45, 96], ⟨39, true, (490563/1000000)⟩⟩, ⟨.polynomial 76, [48, 11, 91], ⟨14, true, (493341/1000000)⟩⟩, ⟨.polynomial 44, [111, 12, 9], ⟨15, true, (219309/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (219309/500000)⟩, ⟨14, true, (493341/1000000)⟩, ⟨39, true, (490563/1000000)⟩, ⟨37, true, (80847/200000)⟩, ⟨579, true, (129879/1000000)⟩, ⟨378, true, (107489/1000000)⟩, ⟨146, false, (298513/500000)⟩, ⟨236, true, (34761/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (219309/500000)⟩, ⟨14, true, (493341/1000000)⟩, ⟨39, true, (490563/1000000)⟩, ⟨37, true, (80847/200000)⟩, ⟨579, true, (129879/1000000)⟩, ⟨378, true, (107489/1000000)⟩, ⟨236, true, (34761/250000)⟩, ⟨27, true, (126623/1000000)⟩, ⟨157, true, (61119/500000)⟩, ⟨127, true, (33521/125000)⟩, ⟨468, true, (144291/1000000)⟩, ⟨567, true, (11529/100000)⟩, ⟨67, true, (33673/200000)⟩, ⟨56, true, (233963/1000000)⟩, ⟨478, true, (40701/250000)⟩, ⟨467, true, (31117/200000)⟩, ⟨267, true, (1603/12500)⟩, ⟨247, true, (22633/100000)⟩, ⟨456, true, (28081/250000)⟩, ⟨568, true, (155369/1000000)⟩, ⟨13, true, (402179/1000000)⟩, ⟨123, true, (402199/1000000)⟩, ⟨139, true, (189811/500000)⟩, ⟨137, true, (172459/500000)⟩, ⟨349, true, (471789/1000000)⟩, ⟨279, true, (148429/1000000)⟩, ⟨79, true, (148789/1000000)⟩, ⟨479, true, (110621/1000000)⟩, ⟨357, true, (52867/250000)⟩, ⟨257, true, (56659/500000)⟩, ⟨269, true, (229221/1000000)⟩, ⟨167, true, (79459/500000)⟩, ⟨347, true, (33521/125000)⟩, ⟨26, true, (20413/200000)⟩, ⟨345, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 30, 31, 38, 39, 40, 42, 43, 46, 52, 53, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [13, 73, 19], ⟨58, true, (120583/250000)⟩⟩, ⟨.polynomial 46, [75, 27, 5], ⟨59, true, (92917/250000)⟩⟩, ⟨.polynomial 47, [14, 75, 55], ⟨78, true, (70873/200000)⟩⟩, ⟨.polynomial 48, [9, 19, 67], ⟨237, true, (90071/250000)⟩⟩, ⟨.polynomial 77, [10, 34, 66], ⟨239, true, (92253/200000)⟩⟩, ⟨.polynomial 78, [22, 14, 61], ⟨124, true, (293749/500000)⟩⟩, ⟨.polynomial 49, [76, 75, 16], ⟨248, true, (330291/1000000)⟩⟩, ⟨.polynomial 50, [24, 32, 34], ⟨249, true, (24269/50000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (24269/50000)⟩, ⟨248, true, (330291/1000000)⟩, ⟨124, true, (293749/500000)⟩, ⟨239, true, (92253/200000)⟩, ⟨237, true, (90071/250000)⟩, ⟨78, true, (70873/200000)⟩, ⟨59, true, (92917/250000)⟩, ⟨58, true, (120583/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [37, 33, 12], ⟨259, true, (195813/500000)⟩⟩, ⟨.polynomial 1, [41, 32, 65], ⟨134, true, (353043/500000)⟩⟩, ⟨.polynomial 52, [38, 71, 14], ⟨359, true, (434347/1000000)⟩⟩, ⟨.polynomial 53, [67, 26, 42], ⟨146, true, (407503/1000000)⟩⟩, ⟨.polynomial 54, [23, 16, 64], ⟨569, true, (338169/1000000)⟩⟩, ⟨.polynomial 56, [33, 77, 16, 78, 49], ⟨36, true, (2364/15625)⟩⟩, ⟨.polynomial 57, [35, 81, 86, 4, 57], ⟨138, true, (156169/1000000)⟩⟩, ⟨.polynomial 58, [36, 79, 11, 80, 51], ⟨236, true, (71527/500000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (71527/500000)⟩, ⟨138, true, (156169/1000000)⟩, ⟨36, true, (2364/15625)⟩, ⟨569, true, (338169/1000000)⟩, ⟨146, true, (407503/1000000)⟩, ⟨359, true, (434347/1000000)⟩, ⟨134, true, (353043/500000)⟩, ⟨259, true, (195813/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [84, 1, 83, 82, 55], ⟨358, true, (47821/500000)⟩⟩, ⟨.polynomial 8, [7, 75, 84, 77, 51], ⟨148, true, (25213/100000)⟩⟩, ⟨.polynomial 79, [38, 74, 19, 41, 57], ⟨17, true, (59203/250000)⟩⟩, ⟨.polynomial 61, [40, 7, 13, 84, 58], ⟨126, true, (15583/62500)⟩⟩, ⟨.polynomial 9, [41, 76, 14, 43, 59], ⟨127, true, (273867/1000000)⟩⟩, ⟨.polynomial 11, [11, 76, 43, 81, 58], ⟨149, true, (128411/1000000)⟩⟩, ⟨.polynomial 14, [12, 96, 78, 98, 45, 97, 67], ⟨347, true, (274371/1000000)⟩⟩, ⟨.polynomial 16, [88, 40, 87, 17, 46, 93, 66], ⟨167, true, (2041/12500)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (2041/12500)⟩, ⟨347, true, (274371/1000000)⟩, ⟨149, true, (128411/1000000)⟩, ⟨127, true, (273867/1000000)⟩, ⟨126, true, (15583/62500)⟩, ⟨17, true, (59203/250000)⟩, ⟨148, true, (25213/100000)⟩, ⟨358, true, (47821/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [89, 16, 86, 18, 46, 94, 67], ⟨169, true, (204673/1000000)⟩⟩, ⟨.polynomial 80, [89, 18, 30, 95, 88, 42, 68], ⟨678, true, (4679/50000)⟩⟩, ⟨.polynomial 19, [101, 49, 85, 46, 100, 16, 63], ⟨47, true, (188971/1000000)⟩⟩, ⟨.polynomial 63, [40, 49, 14, 47, 25, 92, 64], ⟨69, true, (295937/1000000)⟩⟩, ⟨.polynomial 20, [99, 93, 46, 49, 98, 94, 67], ⟨256, true, (142949/1000000)⟩⟩, ⟨.polynomial 64, [99, 52, 44, 50, 46, 94, 68], ⟨267, true, (26401/200000)⟩⟩, ⟨.polynomial 65, [1, 52, 17, 51, 21, 95, 67], ⟨269, true, (129321/500000)⟩⟩, ⟨.polynomial 66, [25, 95, 87, 15, 48, 96, 71], ⟨346, true, (93873/500000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (93873/500000)⟩, ⟨269, true, (129321/500000)⟩, ⟨267, true, (26401/200000)⟩, ⟨256, true, (142949/1000000)⟩, ⟨69, true, (295937/1000000)⟩, ⟨47, true, (188971/1000000)⟩, ⟨678, true, (4679/50000)⟩, ⟨169, true, (204673/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [112, 94, 102, 34, 65, 56, 73], ⟨46, true, (146379/1000000)⟩⟩, ⟨.polynomial 68, [112, 89, 107, 27, 40, 93, 79], ⟨257, true, (14421/125000)⟩⟩, ⟨.polynomial 23, [110, 90, 108, 24, 37, 94, 80], ⟨357, true, (2237/10000)⟩⟩, ⟨.polynomial 24, [109, 17, 32, 95, 34, 91, 81], ⟨578, true, (29767/200000)⟩⟩, ⟨.polynomial 25, [32, 14, 97, 30, 31, 92, 75], ⟨279, true, (82031/500000)⟩⟩, ⟨.polynomial 69, [92, 14, 59, 96, 26, 93, 74], ⟨479, true, (115477/1000000)⟩⟩, ⟨.polynomial 29, [114, 92, 38, 99, 58, 42, 75], ⟨79, true, (83217/500000)⟩⟩, ⟨.polynomial 81, [25, 6, 7], ⟨34, true, (485421/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (485421/1000000)⟩, ⟨79, true, (83217/500000)⟩, ⟨479, true, (115477/1000000)⟩, ⟨279, true, (82031/500000)⟩, ⟨578, true, (29767/200000)⟩, ⟨357, true, (2237/10000)⟩, ⟨257, true, (14421/125000)⟩, ⟨46, true, (146379/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨34, true, (485421/1000000)⟩, ⟨79, true, (83217/500000)⟩, ⟨479, true, (115477/1000000)⟩, ⟨279, true, (82031/500000)⟩, ⟨578, true, (29767/200000)⟩, ⟨357, true, (2237/10000)⟩, ⟨257, true, (14421/125000)⟩, ⟨46, true, (146379/1000000)⟩, ⟨346, true, (93873/500000)⟩, ⟨269, true, (129321/500000)⟩, ⟨267, true, (26401/200000)⟩, ⟨256, true, (142949/1000000)⟩, ⟨69, true, (295937/1000000)⟩, ⟨47, true, (188971/1000000)⟩, ⟨678, true, (4679/50000)⟩, ⟨169, true, (204673/1000000)⟩, ⟨167, true, (2041/12500)⟩, ⟨347, true, (274371/1000000)⟩, ⟨127, true, (273867/1000000)⟩, ⟨126, true, (15583/62500)⟩, ⟨17, true, (59203/250000)⟩, ⟨148, true, (25213/100000)⟩, ⟨358, true, (47821/500000)⟩, ⟨236, true, (71527/500000)⟩, ⟨36, true, (2364/15625)⟩, ⟨569, true, (338169/1000000)⟩, ⟨58, true, (120583/250000)⟩, ⟨27, true, (126623/1000000)⟩, ⟨157, true, (61119/500000)⟩, ⟨468, true, (144291/1000000)⟩, ⟨67, true, (33673/200000)⟩, ⟨478, true, (40701/250000)⟩, ⟨467, true, (31117/200000)⟩, ⟨247, true, (22633/100000)⟩, ⟨26, true, (20413/200000)⟩, ⟨345, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 39, 47, 48, 50, 52, 54, 55, 57, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [24, 30, 62], ⟨37, true, (412661/1000000)⟩⟩, ⟨.polynomial 72, [14, 21, 55], ⟨14, true, (518783/1000000)⟩⟩, ⟨.polynomial 30, [9, 72, 31], ⟨48, true, (38367/100000)⟩⟩, ⟨.polynomial 73, [74, 23, 31], ⟨15, true, (9041/20000)⟩⟩, ⟨.polynomial 32, [27, 71, 12], ⟨234, true, (2119/5000)⟩⟩, ⟨.polynomial 74, [28, 15, 67], ⟨237, true, (368059/1000000)⟩⟩, ⟨.polynomial 82, [39, 24, 60], ⟨124, true, (593197/1000000)⟩⟩, ⟨.polynomial 34, [24, 66, 9], ⟨349, true, (15089/31250)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (15089/31250)⟩, ⟨124, true, (593197/1000000)⟩, ⟨237, true, (368059/1000000)⟩, ⟨234, true, (2119/5000)⟩, ⟨15, true, (9041/20000)⟩, ⟨48, true, (38367/100000)⟩, ⟨14, true, (518783/1000000)⟩, ⟨37, true, (412661/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 36, [71, 70, 24], ⟨137, true, (2183/6250)⟩⟩, ⟨.polynomial 37, [72, 69, 24], ⟨139, true, (390673/1000000)⟩⟩, ⟨.polynomial 38, [64, 42, 26], ⟨146, true, (82373/200000)⟩⟩, ⟨.polynomial 40, [6], ⟨123, true, (2119/5000)⟩⟩, ⟨.polynomial 41, [8], ⟨13, true, (9041/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 75, 43, 37, 10, 78, 44], ⟨468, true, (75557/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [62, 76, 44, 38, 40, 36, 18], ⟨568, true, (6547/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [62, 75, 27, 39, 87, 81, 70], ⟨456, true, (22769/200000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (22769/200000)⟩, ⟨568, true, (6547/40000)⟩, ⟨468, true, (75557/500000)⟩, ⟨13, true, (9041/20000)⟩, ⟨123, true, (2119/5000)⟩, ⟨146, true, (82373/200000)⟩, ⟨139, true, (390673/1000000)⟩, ⟨137, true, (2183/6250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [62, 70, 36, 29, 3, 55], ⟨137, false, (492443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 45, 37, 88, 94, 85, 10], ⟨247, true, (114603/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 46, 38, 89, 52, 29, 37], ⟨267, true, (27497/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 47, 39, 90, 26, 3, 8], ⟨467, true, (32373/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 48, 40, 91, 17, 76, 41], ⟨478, true, (84629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 29, 88, 44, 97, 94, 93], ⟨56, true, (7313/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 30, 89, 45, 49, 21, 35], ⟨67, true, (180443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 31, 90, 46, 29, 28, 80], ⟨567, true, (5889/50000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (5889/50000)⟩, ⟨67, true, (180443/1000000)⟩, ⟨56, true, (7313/31250)⟩, ⟨478, true, (84629/500000)⟩, ⟨467, true, (32373/200000)⟩, ⟨267, true, (27497/200000)⟩, ⟨247, true, (114603/500000)⟩, ⟨137, false, (492443/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [63, 78, 15, 41, 24, 70], ⟨47, false, (80381/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [64, 79, 16, 42, 12, 23], ⟨17, true, (254697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [65, 80, 17, 43, 14, 19], ⟨127, true, (140677/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [66, 81, 18, 44, 66], ⟨147, false, (63211/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [67, 82, 19, 45, 66, 64], ⟨478, false, (2547/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [68, 83, 20, 46, 93, 87], ⟨157, true, (122853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 0, 21, 35, 108, 106, 105], ⟨27, true, (15881/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [14, 47, 93, 94, 18, 30], ⟨36, true, (20413/125000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (20413/125000)⟩, ⟨27, true, (15881/125000)⟩, ⟨157, true, (122853/1000000)⟩, ⟨478, false, (2547/6250)⟩, ⟨147, false, (63211/250000)⟩, ⟨127, true, (140677/500000)⟩, ⟨17, true, (254697/1000000)⟩, ⟨47, false, (80381/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [15, 48, 94, 95, 20, 26], ⟨236, true, (74773/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [16, 49, 95, 96, 97, 38], ⟨356, true, (173311/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [17, 50, 96, 97, 73, 6], ⟨146, false, (296593/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 51, 15, 89, 90, 88, 60], ⟨579, true, (131437/1000000)⟩⟩, ⟨.polynomial 83, [4, 14, 2], ⟨35, true, (570631/1000000)⟩⟩, ⟨.polynomial 43, [5, 14, 99], ⟨37, true, (436747/1000000)⟩⟩, ⟨.polynomial 75, [6, 50, 98], ⟨39, true, (552241/1000000)⟩⟩, ⟨.polynomial 76, [52, 13, 93], ⟨14, true, (134167/250000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (134167/250000)⟩, ⟨39, true, (552241/1000000)⟩, ⟨37, true, (436747/1000000)⟩, ⟨35, true, (570631/1000000)⟩, ⟨579, true, (131437/1000000)⟩, ⟨146, false, (296593/500000)⟩, ⟨356, true, (173311/1000000)⟩, ⟨236, true, (74773/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨14, true, (134167/250000)⟩, ⟨39, true, (552241/1000000)⟩, ⟨37, true, (436747/1000000)⟩, ⟨35, true, (570631/1000000)⟩, ⟨579, true, (131437/1000000)⟩, ⟨236, true, (74773/500000)⟩, ⟨27, true, (15881/125000)⟩, ⟨157, true, (122853/1000000)⟩, ⟨478, false, (2547/6250)⟩, ⟨127, true, (140677/500000)⟩, ⟨17, true, (254697/1000000)⟩, ⟨47, false, (80381/250000)⟩, ⟨567, true, (5889/50000)⟩, ⟨67, true, (180443/1000000)⟩, ⟨56, true, (7313/31250)⟩, ⟨478, true, (84629/500000)⟩, ⟨467, true, (32373/200000)⟩, ⟨267, true, (27497/200000)⟩, ⟨247, true, (114603/500000)⟩, ⟨137, false, (492443/1000000)⟩, ⟨456, true, (22769/200000)⟩, ⟨568, true, (6547/40000)⟩, ⟨468, true, (75557/500000)⟩, ⟨13, true, (9041/20000)⟩, ⟨123, true, (2119/5000)⟩, ⟨139, true, (390673/1000000)⟩, ⟨137, true, (2183/6250)⟩, ⟨349, true, (15089/31250)⟩, ⟨79, true, (83217/500000)⟩, ⟨479, true, (115477/1000000)⟩, ⟨279, true, (82031/500000)⟩, ⟨357, true, (2237/10000)⟩, ⟨269, true, (129321/500000)⟩, ⟨678, true, (4679/50000)⟩, ⟨167, true, (2041/12500)⟩, ⟨347, true, (274371/1000000)⟩, ⟨26, true, (20413/200000)⟩, ⟨345, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 41, 42, 43, 45, 49, 54, 56, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [72, 10, 7], ⟨15, true, (9411/20000)⟩⟩, ⟨.polynomial 45, [15, 72, 22], ⟨58, true, (490691/1000000)⟩⟩, ⟨.polynomial 46, [74, 30, 6], ⟨59, true, (390871/1000000)⟩⟩, ⟨.polynomial 47, [16, 74, 36], ⟨78, true, (367023/1000000)⟩⟩, ⟨.polynomial 48, [9, 21, 68], ⟨237, true, (380031/1000000)⟩⟩, ⟨.polynomial 77, [10, 37, 67], ⟨239, true, (125297/250000)⟩⟩, ⟨.polynomial 78, [24, 15, 62], ⟨124, true, (15089/25000)⟩⟩, ⟨.polynomial 50, [25, 37, 36], ⟨249, true, (101749/200000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (101749/200000)⟩, ⟨124, true, (15089/25000)⟩, ⟨239, true, (125297/250000)⟩, ⟨237, true, (380031/1000000)⟩, ⟨78, true, (367023/1000000)⟩, ⟨59, true, (390871/1000000)⟩, ⟨58, true, (490691/1000000)⟩, ⟨15, true, (9411/20000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 1, [43, 34, 64], ⟨134, true, (716651/1000000)⟩⟩, ⟨.polynomial 84, [40, 35, 16], ⟨135, true, (695833/1000000)⟩⟩, ⟨.polynomial 52, [41, 71, 14], ⟨359, true, (448137/1000000)⟩⟩, ⟨.polynomial 53, [67, 27, 45], ⟨146, true, (83629/200000)⟩⟩, ⟨.polynomial 85, [28, 41, 66], ⟨469, true, (185171/500000)⟩⟩, ⟨.polynomial 54, [25, 17, 67], ⟨569, true, (342217/1000000)⟩⟩, ⟨.polynomial 56, [37, 78, 16, 79, 33], ⟨36, true, (167853/1000000)⟩⟩, ⟨.polynomial 57, [39, 81, 85, 6, 60], ⟨138, true, (80351/500000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (80351/500000)⟩, ⟨36, true, (167853/1000000)⟩, ⟨569, true, (342217/1000000)⟩, ⟨469, true, (185171/500000)⟩, ⟨146, true, (83629/200000)⟩, ⟨359, true, (448137/1000000)⟩, ⟨135, true, (695833/1000000)⟩, ⟨134, true, (716651/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [40, 80, 11, 81, 35], ⟨236, true, (75903/500000)⟩⟩, ⟨.polynomial 59, [84, 1, 83, 7, 58], ⟨358, true, (3859/40000)⟩⟩, ⟨.polynomial 8, [9, 76, 84, 78, 55], ⟨148, true, (255341/1000000)⟩⟩, ⟨.polynomial 79, [42, 75, 19, 45, 60], ⟨17, true, (10473/40000)⟩⟩, ⟨.polynomial 61, [44, 8, 13, 85, 61], ⟨126, true, (13311/50000)⟩⟩, ⟨.polynomial 9, [45, 77, 14, 47, 62], ⟨127, true, (285483/1000000)⟩⟩, ⟨.polynomial 10, [12, 78, 48, 82, 63], ⟨157, true, (123047/1000000)⟩⟩, ⟨.polynomial 11, [14, 78, 48, 83, 62], ⟨149, true, (131089/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (131089/1000000)⟩, ⟨157, true, (123047/1000000)⟩, ⟨127, true, (285483/1000000)⟩, ⟨126, true, (13311/50000)⟩, ⟨17, true, (10473/40000)⟩, ⟨148, true, (255341/1000000)⟩, ⟨358, true, (3859/40000)⟩, ⟨236, true, (75903/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 86, [96, 39, 20, 83, 35], ⟨578, true, (155117/1000000)⟩⟩, ⟨.polynomial 14, [16, 97, 81, 28, 51, 98, 72], ⟨347, true, (138693/500000)⟩⟩, ⟨.polynomial 16, [91, 44, 90, 19, 52, 94, 71], ⟨167, true, (166563/1000000)⟩⟩, ⟨.polynomial 17, [92, 19, 89, 20, 52, 95, 72], ⟨169, true, (105893/500000)⟩⟩, ⟨.polynomial 19, [101, 54, 87, 51, 100, 19, 67], ⟨47, true, (98143/500000)⟩⟩, ⟨.polynomial 63, [43, 54, 15, 52, 26, 94, 68], ⟨69, true, (322277/1000000)⟩⟩, ⟨.polynomial 20, [99, 95, 50, 54, 98, 20, 71], ⟨256, true, (18331/125000)⟩⟩, ⟨.polynomial 64, [99, 57, 47, 55, 49, 96, 72], ⟨267, true, (34911/250000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (34911/250000)⟩, ⟨256, true, (18331/125000)⟩, ⟨69, true, (322277/1000000)⟩, ⟨47, true, (98143/500000)⟩, ⟨169, true, (105893/500000)⟩, ⟨167, true, (166563/1000000)⟩, ⟨347, true, (138693/500000)⟩, ⟨578, true, (155117/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 87, [100, 57, 19, 56, 24, 97, 73], ⟨269, true, (274499/1000000)⟩⟩, ⟨.polynomial 88, [33, 97, 89, 18, 4, 98, 79], ⟨346, true, (100433/500000)⟩⟩, ⟨.polynomial 89, [33, 98, 11, 19, 106, 99, 80], ⟨356, true, (10949/62500)⟩⟩, ⟨.polynomial 67, [112, 97, 103, 36, 71, 62, 78], ⟨46, true, (19437/125000)⟩⟩, ⟨.polynomial 68, [112, 92, 108, 29, 42, 96, 84], ⟨257, true, (117421/1000000)⟩⟩, ⟨.polynomial 23, [40, 93, 109, 28, 39, 97, 85], ⟨357, true, (369/1600)⟩⟩, ⟨.polynomial 90, [40, 14, 99, 38, 39, 94, 79], ⟨79, true, (90429/500000)⟩⟩, ⟨.polynomial 25, [34, 15, 100, 32, 33, 95, 80], ⟨279, true, (21757/125000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (21757/125000)⟩, ⟨79, true, (90429/500000)⟩, ⟨357, true, (369/1600)⟩, ⟨257, true, (117421/1000000)⟩, ⟨46, true, (19437/125000)⟩, ⟨356, true, (10949/62500)⟩, ⟨346, true, (100433/500000)⟩, ⟨269, true, (274499/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (21757/125000)⟩, ⟨79, true, (90429/500000)⟩, ⟨357, true, (369/1600)⟩, ⟨257, true, (117421/1000000)⟩, ⟨46, true, (19437/125000)⟩, ⟨356, true, (10949/62500)⟩, ⟨346, true, (100433/500000)⟩, ⟨269, true, (274499/1000000)⟩, ⟨267, true, (34911/250000)⟩, ⟨256, true, (18331/125000)⟩, ⟨69, true, (322277/1000000)⟩, ⟨47, true, (98143/500000)⟩, ⟨169, true, (105893/500000)⟩, ⟨167, true, (166563/1000000)⟩, ⟨347, true, (138693/500000)⟩, ⟨578, true, (155117/1000000)⟩, ⟨157, true, (123047/1000000)⟩, ⟨127, true, (285483/1000000)⟩, ⟨126, true, (13311/50000)⟩, ⟨17, true, (10473/40000)⟩, ⟨148, true, (255341/1000000)⟩, ⟨358, true, (3859/40000)⟩, ⟨236, true, (75903/500000)⟩, ⟨36, true, (167853/1000000)⟩, ⟨569, true, (342217/1000000)⟩, ⟨359, true, (448137/1000000)⟩, ⟨58, true, (490691/1000000)⟩, ⟨27, true, (15881/125000)⟩, ⟨478, false, (2547/6250)⟩, ⟨67, true, (180443/1000000)⟩, ⟨56, true, (7313/31250)⟩, ⟨478, true, (84629/500000)⟩, ⟨467, true, (32373/200000)⟩, ⟨247, true, (114603/500000)⟩, ⟨468, true, (75557/500000)⟩, ⟨139, true, (390673/1000000)⟩, ⟨137, true, (2183/6250)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 38, 46, 48, 53, 54, 55, 56, 58, 62, 65, 66, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [55, 14, 35, 59, 25, 56, 39], ⟨479, true, (118433/1000000)⟩⟩, ⟨.polynomial 81, [24, 5, 7], ⟨34, true, (104843/200000)⟩⟩, ⟨.polynomial 91, [25, 32, 7], ⟨35, true, (577053/1000000)⟩⟩, ⟨.polynomial 71, [26, 32, 67], ⟨37, true, (27581/62500)⟩⟩, ⟨.polynomial 72, [15, 23, 60], ⟨14, true, (551111/1000000)⟩⟩, ⟨.polynomial 30, [9, 76, 39], ⟨48, true, (39961/100000)⟩⟩, ⟨.polynomial 73, [78, 25, 22], ⟨15, true, (29867/62500)⟩⟩, ⟨.polynomial 32, [29, 75, 13], ⟨234, true, (55709/125000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (55709/125000)⟩, ⟨15, true, (29867/62500)⟩, ⟨48, true, (39961/100000)⟩, ⟨14, true, (551111/1000000)⟩, ⟨37, true, (27581/62500)⟩, ⟨35, true, (577053/1000000)⟩, ⟨34, true, (104843/200000)⟩, ⟨479, true, (118433/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [30, 16, 72], ⟨237, true, (7689/20000)⟩⟩, ⟨.polynomial 82, [42, 26, 65], ⟨124, true, (607689/1000000)⟩⟩, ⟨.polynomial 92, [51, 16, 75], ⟨146, false, (582629/1000000)⟩⟩, ⟨.polynomial 93, [25, 47, 67], ⟨134, true, (359833/500000)⟩⟩, ⟨.polynomial 94, [14, 48, 28], ⟨135, true, (87869/125000)⟩⟩, ⟨.polynomial 36, [78, 77, 26], ⟨137, true, (352563/1000000)⟩⟩, ⟨.polynomial 37, [79, 76, 26], ⟨139, true, (198893/500000)⟩⟩, ⟨.polynomial 38, [71, 47, 28], ⟨146, true, (105357/250000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (105357/250000)⟩, ⟨139, true, (198893/500000)⟩, ⟨137, true, (352563/1000000)⟩, ⟨135, true, (87869/125000)⟩, ⟨134, true, (359833/500000)⟩, ⟨146, false, (582629/1000000)⟩, ⟨124, true, (607689/1000000)⟩, ⟨237, true, (7689/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 95, [48, 44], ⟨678, true, (12173/125000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (55709/125000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (29867/62500)⟩⟩, ⟨.polynomial 42, [6], ⟨345, false, (37131/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [70, 84, 49, 43, 14, 86, 51], ⟨468, true, (156867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [71, 85, 50, 44, 47, 42, 36], ⟨568, true, (84183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 84, 32, 45, 95, 89, 79], ⟨456, true, (1794/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [71, 79, 42, 34, 4, 64], ⟨137, false, (480739/1000000)⟩⟩]
def state35 : List Endpoint := [⟨137, false, (480739/1000000)⟩, ⟨456, true, (1794/15625)⟩, ⟨568, true, (84183/500000)⟩, ⟨468, true, (156867/1000000)⟩, ⟨345, false, (37131/125000)⟩, ⟨13, true, (29867/62500)⟩, ⟨123, true, (55709/125000)⟩, ⟨678, true, (12173/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 40, 43, 96, 101, 93, 14], ⟨247, true, (11563/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 41, 44, 97, 62, 34, 43], ⟨267, true, (71441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 42, 45, 98, 24, 93, 14], ⟨347, true, (141109/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 43, 46, 99, 31, 4, 11], ⟨467, true, (33121/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [75, 44, 47, 100, 22, 86, 48], ⟨478, true, (173039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 35, 97, 51, 105, 26, 102], ⟨56, true, (29411/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [75, 36, 98, 52, 57, 26, 41], ⟨67, true, (93627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [76, 37, 99, 53, 34, 33, 90], ⟨567, true, (4793/40000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (4793/40000)⟩, ⟨67, true, (93627/500000)⟩, ⟨56, true, (29411/125000)⟩, ⟨478, true, (173039/1000000)⟩, ⟨467, true, (33121/200000)⟩, ⟨347, true, (141109/500000)⟩, ⟨267, true, (71441/500000)⟩, ⟨247, true, (11563/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨567, true, (4793/40000)⟩, ⟨67, true, (93627/500000)⟩, ⟨56, true, (29411/125000)⟩, ⟨478, true, (173039/1000000)⟩, ⟨467, true, (33121/200000)⟩, ⟨347, true, (141109/500000)⟩, ⟨267, true, (71441/500000)⟩, ⟨247, true, (11563/50000)⟩, ⟨137, false, (480739/1000000)⟩, ⟨456, true, (1794/15625)⟩, ⟨568, true, (84183/500000)⟩, ⟨468, true, (156867/1000000)⟩, ⟨345, false, (37131/125000)⟩, ⟨13, true, (29867/62500)⟩, ⟨123, true, (55709/125000)⟩, ⟨678, true, (12173/125000)⟩, ⟨139, true, (198893/500000)⟩, ⟨137, true, (352563/1000000)⟩, ⟨135, true, (87869/125000)⟩, ⟨146, false, (582629/1000000)⟩, ⟨124, true, (607689/1000000)⟩, ⟨237, true, (7689/20000)⟩, ⟨14, true, (551111/1000000)⟩, ⟨37, true, (27581/62500)⟩, ⟨34, true, (104843/200000)⟩, ⟨479, true, (118433/1000000)⟩, ⟨279, true, (21757/125000)⟩, ⟨79, true, (90429/500000)⟩, ⟨357, true, (369/1600)⟩, ⟨269, true, (274499/1000000)⟩, ⟨69, true, (322277/1000000)⟩, ⟨47, true, (98143/500000)⟩, ⟨167, true, (166563/1000000)⟩, ⟨569, true, (342217/1000000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 39, 42, 43, 45, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [38, 53, 17, 5, 24, 45], ⟨47, false, (78647/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 54, 18, 6, 14, 23], ⟨17, true, (4256/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 55, 19, 7, 16, 22], ⟨127, true, (145863/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [41, 56, 20, 8, 41], ⟨347, false, (107733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [42, 57, 21, 9, 41, 39], ⟨478, false, (4047/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 58, 22, 10, 23, 62], ⟨157, true, (24853/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 0, 23, 34, 81, 79, 78], ⟨27, true, (15921/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [15, 39, 68, 69, 20, 30], ⟨36, true, (35563/200000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (35563/200000)⟩, ⟨27, true, (15921/125000)⟩, ⟨157, true, (24853/200000)⟩, ⟨478, false, (4047/10000)⟩, ⟨347, false, (107733/250000)⟩, ⟨127, true, (145863/500000)⟩, ⟨17, true, (4256/15625)⟩, ⟨47, false, (78647/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [16, 40, 69, 70, 22, 29], ⟨236, true, (40147/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [17, 41, 70, 71, 27, 37], ⟨356, true, (90301/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [29, 42, 14, 63, 64, 62, 43], ⟨579, true, (6639/50000)⟩⟩, ⟨.polynomial 83, [3, 13, 1], ⟨35, true, (118741/200000)⟩⟩, ⟨.polynomial 43, [4, 13, 73], ⟨37, true, (458069/1000000)⟩⟩, ⟨.polynomial 75, [5, 43, 72], ⟨39, true, (148273/250000)⟩⟩, ⟨.polynomial 76, [45, 12, 67], ⟨14, true, (56167/100000)⟩⟩, ⟨.polynomial 44, [84, 13, 9], ⟨15, true, (489649/1000000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (489649/1000000)⟩, ⟨14, true, (56167/100000)⟩, ⟨39, true, (148273/250000)⟩, ⟨37, true, (458069/1000000)⟩, ⟨35, true, (118741/200000)⟩, ⟨579, true, (6639/50000)⟩, ⟨356, true, (90301/500000)⟩, ⟨236, true, (40147/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [18, 84, 26], ⟨58, true, (248327/500000)⟩⟩, ⟨.polynomial 46, [86, 44, 6], ⟨59, true, (203319/500000)⟩⟩, ⟨.polynomial 47, [19, 86, 33], ⟨78, true, (188819/500000)⟩⟩, ⟨.polynomial 48, [10, 25, 80], ⟨237, true, (39647/100000)⟩⟩, ⟨.polynomial 77, [11, 49, 79], ⟨239, true, (528087/1000000)⟩⟩, ⟨.polynomial 78, [28, 18, 74], ⟨124, true, (307993/500000)⟩⟩, ⟨.polynomial 50, [29, 48, 47], ⟨249, true, (523749/1000000)⟩⟩, ⟨.polynomial 1, [28, 40, 76], ⟨134, true, (727781/1000000)⟩⟩]
def state39 : List Endpoint := [⟨134, true, (727781/1000000)⟩, ⟨249, true, (523749/1000000)⟩, ⟨124, true, (307993/500000)⟩, ⟨239, true, (528087/1000000)⟩, ⟨237, true, (39647/100000)⟩, ⟨78, true, (188819/500000)⟩, ⟨59, true, (203319/500000)⟩, ⟨58, true, (248327/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [29, 82, 49], ⟨349, true, (493651/1000000)⟩⟩, ⟨.polynomial 84, [53, 42, 19], ⟨135, true, (707453/1000000)⟩⟩, ⟨.polynomial 52, [54, 84, 15], ⟨359, true, (91281/200000)⟩⟩, ⟨.polynomial 53, [80, 31, 59], ⟨146, true, (26573/62500)⟩⟩, ⟨.polynomial 85, [32, 53, 79], ⟨469, true, (188519/500000)⟩⟩, ⟨.polynomial 54, [29, 18, 80], ⟨569, true, (69121/200000)⟩⟩, ⟨.polynomial 56, [43, 91, 17, 92, 38], ⟨36, true, (181059/1000000)⟩⟩, ⟨.polynomial 57, [45, 94, 98, 7, 73], ⟨138, true, (20669/125000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (20669/125000)⟩, ⟨36, true, (181059/1000000)⟩, ⟨569, true, (69121/200000)⟩, ⟨469, true, (188519/500000)⟩, ⟨146, true, (26573/62500)⟩, ⟨359, true, (91281/200000)⟩, ⟨135, true, (707453/1000000)⟩, ⟨349, true, (493651/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [46, 93, 12, 94, 40], ⟨236, true, (81457/500000)⟩⟩, ⟨.polynomial 59, [97, 1, 96, 7, 71], ⟨358, true, (98363/1000000)⟩⟩, ⟨.polynomial 8, [10, 89, 97, 91, 46], ⟨148, true, (266521/1000000)⟩⟩, ⟨.polynomial 79, [48, 88, 20, 52, 73], ⟨17, true, (276631/1000000)⟩⟩, ⟨.polynomial 61, [50, 8, 14, 98, 74], ⟨126, true, (35193/125000)⟩⟩, ⟨.polynomial 9, [51, 90, 15, 54, 75], ⟨127, true, (295063/1000000)⟩⟩, ⟨.polynomial 11, [14, 90, 54, 95, 74], ⟨149, true, (16659/125000)⟩⟩, ⟨.polynomial 86, [108, 42, 20, 95, 38], ⟨578, true, (162793/1000000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (162793/1000000)⟩, ⟨149, true, (16659/125000)⟩, ⟨127, true, (295063/1000000)⟩, ⟨126, true, (35193/125000)⟩, ⟨17, true, (276631/1000000)⟩, ⟨148, true, (266521/1000000)⟩, ⟨358, true, (98363/1000000)⟩, ⟨236, true, (81457/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨578, true, (162793/1000000)⟩, ⟨149, true, (16659/125000)⟩, ⟨127, true, (295063/1000000)⟩, ⟨126, true, (35193/125000)⟩, ⟨17, true, (276631/1000000)⟩, ⟨148, true, (266521/1000000)⟩, ⟨358, true, (98363/1000000)⟩, ⟨236, true, (81457/500000)⟩, ⟨36, true, (181059/1000000)⟩, ⟨569, true, (69121/200000)⟩, ⟨469, true, (188519/500000)⟩, ⟨359, true, (91281/200000)⟩, ⟨135, true, (707453/1000000)⟩, ⟨349, true, (493651/1000000)⟩, ⟨134, true, (727781/1000000)⟩, ⟨249, true, (523749/1000000)⟩, ⟨124, true, (307993/500000)⟩, ⟨239, true, (528087/1000000)⟩, ⟨237, true, (39647/100000)⟩, ⟨59, true, (203319/500000)⟩, ⟨58, true, (248327/500000)⟩, ⟨15, true, (489649/1000000)⟩, ⟨14, true, (56167/100000)⟩, ⟨39, true, (148273/250000)⟩, ⟨37, true, (458069/1000000)⟩, ⟨35, true, (118741/200000)⟩, ⟨27, true, (15921/125000)⟩, ⟨478, false, (4047/10000)⟩, ⟨347, false, (107733/250000)⟩, ⟨67, true, (93627/500000)⟩, ⟨56, true, (29411/125000)⟩, ⟨478, true, (173039/1000000)⟩, ⟨467, true, (33121/200000)⟩, ⟨247, true, (11563/50000)⟩, ⟨456, true, (1794/15625)⟩, ⟨468, true, (156867/1000000)⟩, ⟨13, true, (29867/62500)⟩, ⟨123, true, (55709/125000)⟩, ⟨139, true, (198893/500000)⟩, ⟨137, true, (352563/1000000)⟩, ⟨357, true, (369/1600)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 33, 35, 36, 41, 42, 43, 44, 47, 49, 51, 53, 54, 56, 57, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 96, [40, 60, 39, 63, 28], ⟨157, true, (62929/500000)⟩⟩, ⟨.polynomial 14, [15, 77, 61, 26, 40, 78, 52], ⟨347, true, (70777/250000)⟩⟩, ⟨.polynomial 16, [71, 35, 70, 18, 41, 74, 51], ⟨167, true, (84533/500000)⟩⟩, ⟨.polynomial 17, [72, 18, 69, 19, 41, 75, 52], ⟨169, true, (108327/500000)⟩⟩, ⟨.polynomial 19, [81, 43, 67, 40, 80, 18, 47], ⟨47, true, (100443/500000)⟩⟩, ⟨.polynomial 63, [35, 43, 14, 41, 24, 74, 48], ⟨69, true, (67671/200000)⟩⟩, ⟨.polynomial 20, [79, 75, 40, 43, 78, 18, 51], ⟨256, true, (30243/200000)⟩⟩, ⟨.polynomial 64, [79, 46, 39, 44, 40, 76, 52], ⟨267, true, (146151/1000000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (146151/1000000)⟩, ⟨256, true, (30243/200000)⟩, ⟨69, true, (67671/200000)⟩, ⟨47, true, (100443/500000)⟩, ⟨169, true, (108327/500000)⟩, ⟨167, true, (84533/500000)⟩, ⟨347, true, (70777/250000)⟩, ⟨157, true, (62929/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [80, 46, 18, 45, 23, 77, 53], ⟨269, true, (72373/250000)⟩⟩, ⟨.polynomial 88, [31, 77, 69, 17, 4, 78, 59], ⟨346, true, (210411/1000000)⟩⟩, ⟨.polynomial 89, [31, 78, 9, 18, 86, 79, 60], ⟨356, true, (184559/1000000)⟩⟩, ⟨.polynomial 67, [92, 77, 83, 34, 52, 24, 58], ⟨46, true, (81003/500000)⟩⟩, ⟨.polynomial 68, [92, 72, 88, 28, 38, 76, 64], ⟨257, true, (119009/1000000)⟩⟩, ⟨.polynomial 23, [38, 73, 89, 27, 37, 77, 65], ⟨357, true, (238347/1000000)⟩⟩, ⟨.polynomial 90, [38, 15, 79, 36, 37, 74, 59], ⟨79, true, (7687/40000)⟩⟩, ⟨.polynomial 25, [33, 16, 80, 31, 32, 75, 60], ⟨279, true, (7267/40000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (7267/40000)⟩, ⟨79, true, (7687/40000)⟩, ⟨357, true, (238347/1000000)⟩, ⟨257, true, (119009/1000000)⟩, ⟨46, true, (81003/500000)⟩, ⟨356, true, (184559/1000000)⟩, ⟨346, true, (210411/1000000)⟩, ⟨269, true, (72373/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [75, 14, 54, 79, 27, 76, 59], ⟨479, true, (3771/31250)⟩⟩, ⟨.polynomial 81, [25, 5, 7], ⟨34, true, (138369/250000)⟩⟩, ⟨.polynomial 91, [26, 48, 7], ⟨35, true, (300453/500000)⟩⟩, ⟨.polynomial 71, [27, 48, 87], ⟨37, true, (461313/1000000)⟩⟩, ⟨.polynomial 72, [15, 24, 80], ⟨14, true, (570517/1000000)⟩⟩, ⟨.polynomial 30, [9, 96, 56], ⟨48, true, (411873/1000000)⟩⟩, ⟨.polynomial 73, [98, 26, 21], ⟨15, true, (495489/1000000)⟩⟩, ⟨.polynomial 32, [30, 95, 13], ⟨234, true, (18653/40000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (18653/40000)⟩, ⟨15, true, (495489/1000000)⟩, ⟨48, true, (411873/1000000)⟩, ⟨14, true, (570517/1000000)⟩, ⟨37, true, (461313/1000000)⟩, ⟨35, true, (300453/500000)⟩, ⟨34, true, (138369/250000)⟩, ⟨479, true, (3771/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [31, 16, 92], ⟨237, true, (80413/200000)⟩⟩, ⟨.polynomial 82, [58, 27, 85], ⟨124, true, (619323/1000000)⟩⟩, ⟨.polynomial 92, [71, 16, 95], ⟨146, false, (143271/250000)⟩⟩, ⟨.polynomial 93, [25, 66, 87], ⟨134, true, (728671/1000000)⟩⟩, ⟨.polynomial 94, [14, 67, 27], ⟨135, true, (22399/31250)⟩⟩, ⟨.polynomial 36, [98, 97, 26], ⟨137, true, (177533/500000)⟩⟩, ⟨.polynomial 37, [99, 96, 26], ⟨139, true, (201327/500000)⟩⟩, ⟨.polynomial 38, [91, 63, 28], ⟨146, true, (427671/1000000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (427671/1000000)⟩, ⟨139, true, (201327/500000)⟩, ⟨137, true, (177533/500000)⟩, ⟨135, true, (22399/31250)⟩, ⟨134, true, (728671/1000000)⟩, ⟨146, false, (143271/250000)⟩, ⟨124, true, (619323/1000000)⟩, ⟨237, true, (80413/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 95, [64, 59], ⟨678, true, (100091/1000000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (18653/40000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (495489/1000000)⟩⟩, ⟨.polynomial 97, [7], ⟨145, false, (271329/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨345, false, (8851/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [91, 105, 66, 45, 15, 107, 68], ⟨468, true, (32249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [92, 106, 67, 46, 58, 44, 38], ⟨568, true, (173657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [92, 105, 33, 47, 116, 110, 100], ⟨456, true, (115409/1000000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (115409/1000000)⟩, ⟨568, true, (173657/1000000)⟩, ⟨468, true, (32249/200000)⟩, ⟨345, false, (8851/31250)⟩, ⟨145, false, (271329/1000000)⟩, ⟨13, true, (495489/1000000)⟩, ⟨123, true, (18653/40000)⟩, ⟨678, true, (100091/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨456, true, (115409/1000000)⟩, ⟨568, true, (173657/1000000)⟩, ⟨468, true, (32249/200000)⟩, ⟨345, false, (8851/31250)⟩, ⟨145, false, (271329/1000000)⟩, ⟨13, true, (495489/1000000)⟩, ⟨123, true, (18653/40000)⟩, ⟨678, true, (100091/1000000)⟩, ⟨146, true, (427671/1000000)⟩, ⟨139, true, (201327/500000)⟩, ⟨137, true, (177533/500000)⟩, ⟨135, true, (22399/31250)⟩, ⟨134, true, (728671/1000000)⟩, ⟨146, false, (143271/250000)⟩, ⟨124, true, (619323/1000000)⟩, ⟨237, true, (80413/200000)⟩, ⟨48, true, (411873/1000000)⟩, ⟨14, true, (570517/1000000)⟩, ⟨37, true, (461313/1000000)⟩, ⟨35, true, (300453/500000)⟩, ⟨34, true, (138369/250000)⟩, ⟨479, true, (3771/31250)⟩, ⟨279, true, (7267/40000)⟩, ⟨79, true, (7687/40000)⟩, ⟨357, true, (238347/1000000)⟩, ⟨257, true, (119009/1000000)⟩, ⟨46, true, (81003/500000)⟩, ⟨346, true, (210411/1000000)⟩, ⟨269, true, (72373/250000)⟩, ⟨256, true, (30243/200000)⟩, ⟨69, true, (67671/200000)⟩, ⟨47, true, (100443/500000)⟩, ⟨167, true, (84533/500000)⟩, ⟨157, true, (62929/500000)⟩, ⟨126, true, (35193/125000)⟩, ⟨17, true, (276631/1000000)⟩, ⟨148, true, (266521/1000000)⟩, ⟨236, true, (81457/500000)⟩, ⟨569, true, (69121/200000)⟩, ⟨27, true, (15921/125000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 37, 39, 43, 44, 45, 47, 49, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [51, 59, 35, 31, 5, 44], ⟨137, false, (59151/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 34, 36, 76, 81, 73, 15], ⟨247, true, (232939/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 35, 37, 77, 42, 31, 36], ⟨267, true, (36989/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 36, 38, 78, 23, 73, 15], ⟨347, true, (145387/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 37, 39, 79, 30, 4, 12], ⟨467, true, (21037/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 38, 40, 80, 21, 66, 41], ⟨478, true, (178259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 33, 77, 43, 85, 25, 82], ⟨56, true, (119349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 34, 78, 44, 46, 25, 38], ⟨67, true, (48143/250000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (48143/250000)⟩, ⟨56, true, (119349/500000)⟩, ⟨478, true, (178259/1000000)⟩, ⟨467, true, (21037/125000)⟩, ⟨347, true, (145387/500000)⟩, ⟨267, true, (36989/250000)⟩, ⟨247, true, (232939/1000000)⟩, ⟨137, false, (59151/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 35, 79, 45, 33, 32, 70], ⟨567, true, (30443/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [53, 68, 19, 5, 29, 60], ⟨47, false, (309333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 69, 20, 6, 15, 27], ⟨17, true, (35461/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 70, 21, 7, 17, 25], ⟨127, true, (60073/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [56, 71, 22, 8, 56], ⟨347, false, (428429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [57, 72, 23, 9, 16, 17], ⟨457, false, (164547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [58, 73, 24, 10, 57, 55], ⟨478, false, (402549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 74, 25, 11, 26, 78], ⟨157, true, (31521/250000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (31521/250000)⟩, ⟨478, false, (402549/1000000)⟩, ⟨457, false, (164547/1000000)⟩, ⟨347, false, (428429/1000000)⟩, ⟨127, true, (60073/200000)⟩, ⟨17, true, (35461/125000)⟩, ⟨47, false, (309333/1000000)⟩, ⟨567, true, (30443/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 0, 26, 40, 97, 95, 94], ⟨27, true, (31903/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [16, 49, 84, 85, 22, 35], ⟨36, true, (188041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [17, 50, 85, 86, 24, 33], ⟨236, true, (34133/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 51, 14, 78, 79, 77, 57], ⟨579, true, (16749/125000)⟩⟩, ⟨.polynomial 98, [2, 46, 47], ⟨34, true, (280229/500000)⟩⟩, ⟨.polynomial 43, [3, 13, 88], ⟨37, true, (473613/1000000)⟩⟩, ⟨.polynomial 75, [4, 52, 87], ⟨39, true, (154849/250000)⟩⟩, ⟨.polynomial 76, [54, 12, 82], ⟨14, true, (288787/500000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (288787/500000)⟩, ⟨39, true, (154849/250000)⟩, ⟨37, true, (473613/1000000)⟩, ⟨34, true, (280229/500000)⟩, ⟨579, true, (16749/125000)⟩, ⟨236, true, (34133/200000)⟩, ⟨36, true, (188041/1000000)⟩, ⟨27, true, (31903/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 44, [99, 13, 8], ⟨15, true, (125693/250000)⟩⟩, ⟨.polynomial 45, [18, 99, 26], ⟨58, true, (101071/200000)⟩⟩, ⟨.polynomial 46, [101, 49, 6], ⟨59, true, (419167/1000000)⟩⟩, ⟨.polynomial 47, [19, 101, 34], ⟨78, true, (385663/1000000)⟩⟩, ⟨.polynomial 0, [9, 99, 55], ⟨234, true, (118519/250000)⟩⟩, ⟨.polynomial 48, [10, 26, 96], ⟨237, true, (411621/1000000)⟩⟩, ⟨.polynomial 77, [11, 58, 95], ⟨239, true, (553157/1000000)⟩⟩, ⟨.polynomial 78, [29, 19, 90], ⟨124, true, (9786/15625)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (9786/15625)⟩, ⟨239, true, (553157/1000000)⟩, ⟨237, true, (411621/1000000)⟩, ⟨234, true, (118519/250000)⟩, ⟨78, true, (385663/1000000)⟩, ⟨59, true, (419167/1000000)⟩, ⟨58, true, (101071/200000)⟩, ⟨15, true, (125693/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨124, true, (9786/15625)⟩, ⟨239, true, (553157/1000000)⟩, ⟨237, true, (411621/1000000)⟩, ⟨234, true, (118519/250000)⟩, ⟨78, true, (385663/1000000)⟩, ⟨59, true, (419167/1000000)⟩, ⟨58, true, (101071/200000)⟩, ⟨15, true, (125693/250000)⟩, ⟨14, true, (288787/500000)⟩, ⟨39, true, (154849/250000)⟩, ⟨37, true, (473613/1000000)⟩, ⟨34, true, (280229/500000)⟩, ⟨579, true, (16749/125000)⟩, ⟨27, true, (31903/250000)⟩, ⟨157, true, (31521/250000)⟩, ⟨478, false, (402549/1000000)⟩, ⟨457, false, (164547/1000000)⟩, ⟨347, false, (428429/1000000)⟩, ⟨47, false, (309333/1000000)⟩, ⟨567, true, (30443/250000)⟩, ⟨67, true, (48143/250000)⟩, ⟨56, true, (119349/500000)⟩, ⟨478, true, (178259/1000000)⟩, ⟨467, true, (21037/125000)⟩, ⟨347, true, (145387/500000)⟩, ⟨247, true, (232939/1000000)⟩, ⟨137, false, (59151/125000)⟩, ⟨456, true, (115409/1000000)⟩, ⟨468, true, (32249/200000)⟩, ⟨345, false, (8851/31250)⟩, ⟨13, true, (495489/1000000)⟩, ⟨123, true, (18653/40000)⟩, ⟨139, true, (201327/500000)⟩, ⟨137, true, (177533/500000)⟩, ⟨479, true, (3771/31250)⟩, ⟨279, true, (7267/40000)⟩, ⟨357, true, (238347/1000000)⟩, ⟨257, true, (119009/1000000)⟩, ⟨167, true, (84533/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 41, 42, 53, 54, 56, 57, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [25, 35, 34], ⟨249, true, (267643/500000)⟩⟩, ⟨.polynomial 51, [38, 36, 13], ⟨259, true, (108669/250000)⟩⟩, ⟨.polynomial 1, [26, 35, 60], ⟨134, true, (18471/25000)⟩⟩, ⟨.polynomial 2, [27, 66, 37], ⟨349, true, (252223/500000)⟩⟩, ⟨.polynomial 84, [40, 37, 18], ⟨135, true, (719497/1000000)⟩⟩, ⟨.polynomial 52, [41, 68, 17], ⟨359, true, (465339/1000000)⟩⟩, ⟨.polynomial 53, [64, 29, 44], ⟨146, true, (215181/500000)⟩⟩, ⟨.polynomial 54, [26, 19, 63], ⟨569, true, (87191/250000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (87191/250000)⟩, ⟨146, true, (215181/500000)⟩, ⟨359, true, (465339/1000000)⟩, ⟨135, true, (719497/1000000)⟩, ⟨349, true, (252223/500000)⟩, ⟨134, true, (18471/25000)⟩, ⟨259, true, (108669/250000)⟩, ⟨249, true, (267643/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [38, 74, 18, 75, 34], ⟨36, true, (95229/500000)⟩⟩, ⟨.polynomial 57, [40, 77, 80, 6, 56], ⟨138, true, (169821/1000000)⟩⟩, ⟨.polynomial 58, [41, 76, 12, 77, 36], ⟨236, true, (172543/1000000)⟩⟩, ⟨.polynomial 59, [80, 1, 79, 6, 54], ⟨358, true, (100271/1000000)⟩⟩, ⟨.polynomial 99, [15, 73, 37, 81, 29], ⟨245, true, (170059/1000000)⟩⟩, ⟨.polynomial 8, [10, 73, 81, 75, 42], ⟨148, true, (283153/1000000)⟩⟩, ⟨.polynomial 79, [44, 72, 22, 47, 57], ⟨17, true, (286547/1000000)⟩⟩, ⟨.polynomial 61, [46, 8, 15, 82, 58], ⟨126, true, (295421/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (295421/1000000)⟩, ⟨17, true, (286547/1000000)⟩, ⟨148, true, (283153/1000000)⟩, ⟨245, true, (170059/1000000)⟩, ⟨358, true, (100271/1000000)⟩, ⟨236, true, (172543/1000000)⟩, ⟨138, true, (169821/1000000)⟩, ⟨36, true, (95229/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 9, [47, 74, 16, 49, 59], ⟨127, true, (303193/1000000)⟩⟩, ⟨.polynomial 11, [14, 74, 49, 79, 58], ⟨149, true, (135131/1000000)⟩⟩, ⟨.polynomial 86, [91, 40, 22, 79, 36], ⟨578, true, (169541/1000000)⟩⟩, ⟨.polynomial 96, [55, 77, 52, 80, 36], ⟨157, true, (128813/1000000)⟩⟩, ⟨.polynomial 16, [87, 45, 86, 20, 53, 90, 67], ⟨167, true, (171109/1000000)⟩⟩, ⟨.polynomial 17, [88, 20, 85, 21, 53, 91, 68], ⟨169, true, (220419/1000000)⟩⟩, ⟨.polynomial 19, [96, 55, 83, 52, 95, 19, 63], ⟨47, true, (204447/1000000)⟩⟩, ⟨.polynomial 63, [44, 55, 15, 53, 28, 90, 64], ⟨69, true, (35129/100000)⟩⟩]
def state53 : List Endpoint := [⟨69, true, (35129/100000)⟩, ⟨47, true, (204447/1000000)⟩, ⟨169, true, (220419/1000000)⟩, ⟨167, true, (171109/1000000)⟩, ⟨157, true, (128813/1000000)⟩, ⟨578, true, (169541/1000000)⟩, ⟨149, true, (135131/1000000)⟩, ⟨127, true, (303193/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 20, [11, 91, 51, 55, 94, 19, 67], ⟨256, true, (155787/1000000)⟩⟩, ⟨.polynomial 64, [95, 58, 48, 56, 50, 92, 68], ⟨267, true, (151929/1000000)⟩⟩, ⟨.polynomial 65, [1, 58, 18, 57, 24, 93, 67], ⟨269, true, (151621/500000)⟩⟩, ⟨.polynomial 88, [35, 93, 85, 18, 4, 94, 75], ⟨346, true, (13553/62500)⟩⟩, ⟨.polynomial 89, [35, 94, 8, 19, 101, 95, 76], ⟨356, true, (191671/1000000)⟩⟩, ⟨.polynomial 67, [107, 93, 99, 38, 68, 25, 74], ⟨46, true, (166717/1000000)⟩⟩, ⟨.polynomial 90, [40, 12, 93, 38, 39, 88, 73], ⟨79, true, (200021/1000000)⟩⟩, ⟨.polynomial 25, [33, 13, 94, 31, 32, 89, 74], ⟨279, true, (94303/500000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (94303/500000)⟩, ⟨79, true, (200021/1000000)⟩, ⟨46, true, (166717/1000000)⟩, ⟨356, true, (191671/1000000)⟩, ⟨346, true, (13553/62500)⟩, ⟨269, true, (151621/500000)⟩, ⟨267, true, (151929/1000000)⟩, ⟨256, true, (155787/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 69, [89, 56, 64, 93, 26, 90, 73], ⟨479, true, (2459/20000)⟩⟩, ⟨.polynomial 100, [44, 13, 30, 106, 63, 94, 83], ⟨357, true, (124163/500000)⟩⟩, ⟨.polynomial 81, [25, 4, 6], ⟨34, true, (574023/1000000)⟩⟩, ⟨.polynomial 91, [26, 56, 6], ⟨35, true, (620827/1000000)⟩⟩, ⟨.polynomial 71, [27, 56, 102], ⟨37, true, (47603/100000)⟩⟩, ⟨.polynomial 101, [55, 110, 53], ⟨45, false, (4761/12500)⟩⟩, ⟨.polynomial 72, [15, 23, 96], ⟨14, true, (291997/500000)⟩⟩, ⟨.polynomial 30, [9, 111, 67], ⟨48, true, (210481/500000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (210481/500000)⟩, ⟨14, true, (291997/500000)⟩, ⟨45, false, (4761/12500)⟩, ⟨37, true, (47603/100000)⟩, ⟨35, true, (620827/1000000)⟩, ⟨34, true, (574023/1000000)⟩, ⟨357, true, (124163/500000)⟩, ⟨479, true, (2459/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨48, true, (210481/500000)⟩, ⟨14, true, (291997/500000)⟩, ⟨45, false, (4761/12500)⟩, ⟨37, true, (47603/100000)⟩, ⟨35, true, (620827/1000000)⟩, ⟨34, true, (574023/1000000)⟩, ⟨357, true, (124163/500000)⟩, ⟨479, true, (2459/20000)⟩, ⟨279, true, (94303/500000)⟩, ⟨79, true, (200021/1000000)⟩, ⟨46, true, (166717/1000000)⟩, ⟨346, true, (13553/62500)⟩, ⟨269, true, (151621/500000)⟩, ⟨267, true, (151929/1000000)⟩, ⟨256, true, (155787/1000000)⟩, ⟨69, true, (35129/100000)⟩, ⟨47, true, (204447/1000000)⟩, ⟨169, true, (220419/1000000)⟩, ⟨167, true, (171109/1000000)⟩, ⟨157, true, (128813/1000000)⟩, ⟨578, true, (169541/1000000)⟩, ⟨127, true, (303193/1000000)⟩, ⟨126, true, (295421/1000000)⟩, ⟨17, true, (286547/1000000)⟩, ⟨148, true, (283153/1000000)⟩, ⟨245, true, (170059/1000000)⟩, ⟨358, true, (100271/1000000)⟩, ⟨236, true, (172543/1000000)⟩, ⟨36, true, (95229/500000)⟩, ⟨569, true, (87191/250000)⟩, ⟨146, true, (215181/500000)⟩, ⟨58, true, (101071/200000)⟩, ⟨27, true, (31903/250000)⟩, ⟨478, false, (402549/1000000)⟩, ⟨67, true, (48143/250000)⟩, ⟨478, true, (178259/1000000)⟩, ⟨467, true, (21037/125000)⟩, ⟨247, true, (232939/1000000)⟩, ⟨137, true, (177533/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 46, 53, 55, 60, 62, 63, 65, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 102, [16, 9, 7], ⟨49, true, (263709/500000)⟩⟩, ⟨.polynomial 73, [74, 24, 20], ⟨15, true, (12709/25000)⟩⟩, ⟨.polynomial 32, [29, 72, 13], ⟨234, true, (482391/1000000)⟩⟩, ⟨.polynomial 74, [30, 16, 69], ⟨237, true, (6523/15625)⟩⟩, ⟨.polynomial 82, [41, 25, 62], ⟨124, true, (157283/250000)⟩⟩, ⟨.polynomial 92, [16, 72, 35], ⟨134, true, (74021/100000)⟩⟩, ⟨.polynomial 92, [49, 17, 73], ⟨146, false, (566647/1000000)⟩⟩, ⟨.polynomial 94, [13, 45, 26], ⟨135, true, (146441/200000)⟩⟩]
def state56 : List Endpoint := [⟨135, true, (146441/200000)⟩, ⟨146, false, (566647/1000000)⟩, ⟨134, true, (74021/100000)⟩, ⟨124, true, (157283/250000)⟩, ⟨237, true, (6523/15625)⟩, ⟨234, true, (482391/1000000)⟩, ⟨15, true, (12709/25000)⟩, ⟨49, true, (263709/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [75, 74, 26], ⟨137, true, (357109/1000000)⟩⟩, ⟨.polynomial 37, [76, 73, 26], ⟨139, true, (406419/1000000)⟩⟩, ⟨.polynomial 38, [68, 46, 28], ⟨146, true, (86481/200000)⟩⟩, ⟨.polynomial 95, [47, 44], ⟨678, true, (102071/1000000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (482391/1000000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (12709/25000)⟩⟩, ⟨.polynomial 97, [8], ⟨145, false, (25979/100000)⟩⟩, ⟨.polynomial 42, [7], ⟨345, false, (53559/200000)⟩⟩]
def state57 : List Endpoint := [⟨345, false, (53559/200000)⟩, ⟨145, false, (25979/100000)⟩, ⟨13, true, (12709/25000)⟩, ⟨123, true, (482391/1000000)⟩, ⟨678, true, (102071/1000000)⟩, ⟨146, true, (86481/200000)⟩, ⟨139, true, (406419/1000000)⟩, ⟨137, true, (357109/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 27, 26, 44, 89, 22, 77], ⟨567, true, (124633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [69, 83, 51, 45, 17, 85, 52], ⟨468, true, (41313/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [70, 84, 52, 46, 49, 44, 38], ⟨568, true, (178903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [70, 83, 34, 47, 93, 88, 78], ⟨456, true, (57943/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [70, 78, 43, 36, 6, 63], ⟨137, false, (467473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 40, 44, 94, 99, 46, 16], ⟨247, true, (236071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 41, 45, 95, 61, 36, 44], ⟨267, true, (30527/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 42, 46, 96, 28, 92, 17], ⟨347, true, (59667/200000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (59667/200000)⟩, ⟨267, true, (30527/200000)⟩, ⟨247, true, (236071/1000000)⟩, ⟨137, false, (467473/1000000)⟩, ⟨456, true, (57943/500000)⟩, ⟨568, true, (178903/1000000)⟩, ⟨468, true, (41313/250000)⟩, ⟨567, true, (124633/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 43, 47, 97, 34, 4, 13], ⟨467, true, (21301/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 44, 48, 98, 25, 85, 49], ⟨478, true, (45951/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 37, 96, 53, 103, 30, 100], ⟨56, true, (60387/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [74, 38, 97, 54, 59, 30, 43], ⟨67, true, (39359/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [71, 86, 19, 4, 33, 78], ⟨47, false, (152699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [72, 87, 20, 5, 15, 30], ⟨17, true, (467/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [73, 88, 21, 6, 17, 25], ⟨127, true, (30751/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [74, 89, 22, 7, 74], ⟨347, false, (213193/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, false, (213193/500000)⟩, ⟨127, true, (30751/100000)⟩, ⟨17, true, (467/1600)⟩, ⟨47, false, (152699/500000)⟩, ⟨67, true, (39359/200000)⟩, ⟨56, true, (60387/250000)⟩, ⟨478, true, (45951/250000)⟩, ⟨467, true, (21301/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [75, 90, 23, 8, 101, 73], ⟨357, false, (188033/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [76, 91, 24, 9, 17, 18], ⟨457, false, (155963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [77, 92, 25, 10, 76, 74], ⟨478, false, (200397/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [76, 54, 26, 41, 114, 112, 111], ⟨27, true, (127811/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [15, 54, 102, 103, 22, 39], ⟨36, true, (48959/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [16, 55, 103, 104, 24, 33], ⟨236, true, (8951/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [17, 56, 104, 105, 30, 44], ⟨356, true, (48767/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 57, 14, 97, 98, 96, 68], ⟨579, true, (2109/15625)⟩⟩]
def state60 : List Endpoint := [⟨579, true, (2109/15625)⟩, ⟨356, true, (48767/250000)⟩, ⟨236, true, (8951/50000)⟩, ⟨36, true, (48959/250000)⟩, ⟨27, true, (127811/1000000)⟩, ⟨478, false, (200397/500000)⟩, ⟨457, false, (155963/1000000)⟩, ⟨357, false, (188033/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨579, true, (2109/15625)⟩, ⟨356, true, (48767/250000)⟩, ⟨236, true, (8951/50000)⟩, ⟨36, true, (48959/250000)⟩, ⟨27, true, (127811/1000000)⟩, ⟨478, false, (200397/500000)⟩, ⟨457, false, (155963/1000000)⟩, ⟨357, false, (188033/500000)⟩, ⟨347, false, (213193/500000)⟩, ⟨127, true, (30751/100000)⟩, ⟨17, true, (467/1600)⟩, ⟨47, false, (152699/500000)⟩, ⟨67, true, (39359/200000)⟩, ⟨56, true, (60387/250000)⟩, ⟨478, true, (45951/250000)⟩, ⟨467, true, (21301/125000)⟩, ⟨347, true, (59667/200000)⟩, ⟨267, true, (30527/200000)⟩, ⟨247, true, (236071/1000000)⟩, ⟨137, false, (467473/1000000)⟩, ⟨456, true, (57943/500000)⟩, ⟨568, true, (178903/1000000)⟩, ⟨468, true, (41313/250000)⟩, ⟨567, true, (124633/1000000)⟩, ⟨345, false, (53559/200000)⟩, ⟨13, true, (12709/25000)⟩, ⟨123, true, (482391/1000000)⟩, ⟨678, true, (102071/1000000)⟩, ⟨139, true, (406419/1000000)⟩, ⟨137, true, (357109/1000000)⟩, ⟨49, true, (263709/500000)⟩, ⟨45, false, (4761/12500)⟩, ⟨357, true, (124163/500000)⟩, ⟨479, true, (2459/20000)⟩, ⟨279, true, (94303/500000)⟩, ⟨79, true, (200021/1000000)⟩, ⟨46, true, (166717/1000000)⟩, ⟨346, true, (13553/62500)⟩, ⟨269, true, (151621/500000)⟩, ⟨69, true, (35129/100000)⟩, ⟨47, true, (204447/1000000)⟩, ⟨167, true, (171109/1000000)⟩, ⟨157, true, (128813/1000000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 39, 42, 46, 47, 48, 49, 50, 51, 52, 55, 56, 58, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [3, 36, 37], ⟨34, true, (579401/1000000)⟩⟩, ⟨.polynomial 83, [4, 14, 2], ⟨35, true, (158113/250000)⟩⟩, ⟨.polynomial 43, [5, 14, 72], ⟨37, true, (485631/1000000)⟩⟩, ⟨.polynomial 75, [6, 42, 71], ⟨39, true, (320063/500000)⟩⟩, ⟨.polynomial 76, [44, 14, 66], ⟨14, true, (294661/500000)⟩⟩, ⟨.polynomial 103, [41, 81, 27], ⟨48, true, (424969/1000000)⟩⟩, ⟨.polynomial 44, [83, 16, 48], ⟨15, true, (64211/125000)⟩⟩, ⟨.polynomial 45, [20, 83, 28], ⟨58, true, (513451/1000000)⟩⟩]
def state61 : List Endpoint := [⟨58, true, (513451/1000000)⟩, ⟨15, true, (64211/125000)⟩, ⟨48, true, (424969/1000000)⟩, ⟨14, true, (294661/500000)⟩, ⟨39, true, (320063/500000)⟩, ⟨37, true, (485631/1000000)⟩, ⟨35, true, (158113/250000)⟩, ⟨34, true, (579401/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 46, [85, 43, 8], ⟨59, true, (427997/1000000)⟩⟩, ⟨.polynomial 47, [21, 85, 36], ⟨78, true, (195933/500000)⟩⟩, ⟨.polynomial 0, [12, 84, 47], ⟨234, true, (122217/250000)⟩⟩, ⟨.polynomial 48, [13, 28, 81], ⟨237, true, (84931/200000)⟩⟩, ⟨.polynomial 77, [14, 50, 80], ⟨239, true, (287631/500000)⟩⟩, ⟨.polynomial 78, [31, 22, 75], ⟨124, true, (636581/1000000)⟩⟩, ⟨.polynomial 50, [32, 48, 47], ⟨249, true, (547627/1000000)⟩⟩, ⟨.polynomial 1, [31, 44, 77], ⟨134, true, (187111/250000)⟩⟩]
def state62 : List Endpoint := [⟨134, true, (187111/250000)⟩, ⟨249, true, (547627/1000000)⟩, ⟨124, true, (636581/1000000)⟩, ⟨239, true, (287631/500000)⟩, ⟨237, true, (84931/200000)⟩, ⟨234, true, (122217/250000)⟩, ⟨78, true, (195933/500000)⟩, ⟨59, true, (427997/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 2, [32, 83, 49], ⟨349, true, (102857/200000)⟩⟩, ⟨.polynomial 84, [49, 46, 59], ⟨135, true, (91781/125000)⟩⟩, ⟨.polynomial 52, [50, 85, 18], ⟨359, true, (238151/500000)⟩⟩, ⟨.polynomial 53, [81, 34, 60], ⟨146, true, (434517/1000000)⟩⟩, ⟨.polynomial 54, [43, 20, 80], ⟨569, true, (352609/1000000)⟩⟩, ⟨.polynomial 56, [46, 91, 18, 92, 40], ⟨36, true, (98873/500000)⟩⟩, ⟨.polynomial 57, [48, 94, 97, 6, 73], ⟨138, true, (86719/500000)⟩⟩, ⟨.polynomial 58, [49, 93, 11, 94, 42], ⟨236, true, (180449/1000000)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (180449/1000000)⟩, ⟨138, true, (86719/500000)⟩, ⟨36, true, (98873/500000)⟩, ⟨569, true, (352609/1000000)⟩, ⟨146, true, (434517/1000000)⟩, ⟨359, true, (238151/500000)⟩, ⟨135, true, (91781/125000)⟩, ⟨349, true, (102857/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [97, 1, 96, 6, 71], ⟨358, true, (51173/500000)⟩⟩, ⟨.polynomial 104, [19, 88, 55, 89, 56], ⟨489, true, (46509/200000)⟩⟩, ⟨.polynomial 99, [15, 91, 44, 99, 34], ⟨245, true, (175007/1000000)⟩⟩, ⟨.polynomial 8, [11, 91, 99, 93, 51], ⟨148, true, (302811/1000000)⟩⟩, ⟨.polynomial 105, [26, 93, 105, 101, 35], ⟨45, true, (93473/500000)⟩⟩, ⟨.polynomial 79, [54, 91, 24, 58, 76], ⟨17, true, (147023/500000)⟩⟩, ⟨.polynomial 61, [56, 10, 16, 101, 77], ⟨126, true, (153343/500000)⟩⟩, ⟨.polynomial 9, [57, 93, 17, 60, 78], ⟨127, true, (62109/200000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (62109/200000)⟩, ⟨126, true, (153343/500000)⟩, ⟨17, true, (147023/500000)⟩, ⟨45, true, (93473/500000)⟩, ⟨148, true, (302811/1000000)⟩, ⟨245, true, (175007/1000000)⟩, ⟨489, true, (46509/200000)⟩, ⟨358, true, (51173/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 11, [16, 93, 60, 98, 77], ⟨149, true, (136681/1000000)⟩⟩, ⟨.polynomial 96, [65, 95, 62, 98, 41], ⟨157, true, (33013/250000)⟩⟩, ⟨.polynomial 106, [98, 69, 8, 111, 97, 24, 45], ⟨589, true, (15691/62500)⟩⟩, ⟨.polynomial 16, [106, 53, 105, 21, 64, 109, 86], ⟨167, true, (173287/1000000)⟩⟩, ⟨.polynomial 17, [107, 21, 104, 22, 64, 110, 87], ⟨169, true, (224137/1000000)⟩⟩, ⟨.polynomial 19, [8, 66, 102, 62, 114, 21, 82], ⟨47, true, (209519/1000000)⟩⟩, ⟨.polynomial 63, [51, 66, 17, 63, 29, 109, 83], ⟨69, true, (14477/40000)⟩⟩, ⟨.polynomial 20, [12, 110, 59, 65, 113, 21, 86], ⟨256, true, (32051/200000)⟩⟩]
def state65 : List Endpoint := [⟨256, true, (32051/200000)⟩, ⟨69, true, (14477/40000)⟩, ⟨47, true, (209519/1000000)⟩, ⟨169, true, (224137/1000000)⟩, ⟨167, true, (173287/1000000)⟩, ⟨589, true, (15691/62500)⟩, ⟨157, true, (33013/250000)⟩, ⟨149, true, (136681/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨256, true, (32051/200000)⟩, ⟨69, true, (14477/40000)⟩, ⟨47, true, (209519/1000000)⟩, ⟨169, true, (224137/1000000)⟩, ⟨167, true, (173287/1000000)⟩, ⟨589, true, (15691/62500)⟩, ⟨157, true, (33013/250000)⟩, ⟨149, true, (136681/1000000)⟩, ⟨127, true, (62109/200000)⟩, ⟨126, true, (153343/500000)⟩, ⟨17, true, (147023/500000)⟩, ⟨45, true, (93473/500000)⟩, ⟨148, true, (302811/1000000)⟩, ⟨245, true, (175007/1000000)⟩, ⟨358, true, (51173/500000)⟩, ⟨236, true, (180449/1000000)⟩, ⟨36, true, (98873/500000)⟩, ⟨569, true, (352609/1000000)⟩, ⟨146, true, (434517/1000000)⟩, ⟨359, true, (238151/500000)⟩, ⟨349, true, (102857/200000)⟩, ⟨134, true, (187111/250000)⟩, ⟨124, true, (636581/1000000)⟩, ⟨239, true, (287631/500000)⟩, ⟨237, true, (84931/200000)⟩, ⟨58, true, (513451/1000000)⟩, ⟨15, true, (64211/125000)⟩, ⟨14, true, (294661/500000)⟩, ⟨39, true, (320063/500000)⟩, ⟨37, true, (485631/1000000)⟩, ⟨35, true, (158113/250000)⟩, ⟨34, true, (579401/1000000)⟩, ⟨27, true, (127811/1000000)⟩, ⟨478, false, (200397/500000)⟩, ⟨457, false, (155963/1000000)⟩, ⟨47, false, (152699/500000)⟩, ⟨67, true, (39359/200000)⟩, ⟨56, true, (60387/250000)⟩, ⟨478, true, (45951/250000)⟩, ⟨467, true, (21301/125000)⟩, ⟨347, true, (59667/200000)⟩, ⟨247, true, (236071/1000000)⟩, ⟨468, true, (41313/250000)⟩, ⟨13, true, (12709/25000)⟩, ⟨123, true, (482391/1000000)⟩, ⟨139, true, (406419/1000000)⟩, ⟨137, true, (357109/1000000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 32, 33, 35, 36, 37, 38, 39, 44, 45, 46, 51, 52, 53, 54, 55, 56, 58, 62, 65, 66, 68, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 64, [78, 46, 39, 44, 41, 75, 51], ⟨267, true, (6269/40000)⟩⟩, ⟨.polynomial 88, [28, 75, 67, 17, 3, 76, 57], ⟨346, true, (222223/1000000)⟩⟩, ⟨.polynomial 89, [28, 76, 8, 18, 83, 77, 58], ⟨356, true, (49473/250000)⟩⟩, ⟨.polynomial 67, [88, 75, 81, 31, 50, 23, 56], ⟨46, true, (170611/1000000)⟩⟩, ⟨.polynomial 23, [34, 70, 85, 25, 33, 74, 62], ⟨357, true, (50041/200000)⟩⟩, ⟨.polynomial 90, [34, 12, 76, 32, 33, 71, 56], ⟨79, true, (206179/1000000)⟩⟩, ⟨.polynomial 25, [30, 13, 77, 28, 29, 72, 57], ⟨279, true, (194803/1000000)⟩⟩, ⟨.polynomial 69, [72, 47, 52, 76, 26, 73, 56], ⟨479, true, (25063/200000)⟩⟩]
def state66 : List Endpoint := [⟨479, true, (25063/200000)⟩, ⟨279, true, (194803/1000000)⟩, ⟨79, true, (206179/1000000)⟩, ⟨357, true, (50041/200000)⟩, ⟨46, true, (170611/1000000)⟩, ⟨356, true, (49473/250000)⟩, ⟨346, true, (222223/1000000)⟩, ⟨267, true, (6269/40000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 107, [94, 14, 52, 89, 91, 3, 69], ⟨257, true, (60919/500000)⟩⟩, ⟨.polynomial 100, [40, 15, 30, 90, 52, 78, 67], ⟨357, true, (51367/200000)⟩⟩, ⟨.polynomial 81, [26, 6, 8], ⟨34, true, (29529/50000)⟩⟩, ⟨.polynomial 91, [27, 48, 8], ⟨35, true, (318593/500000)⟩⟩, ⟨.polynomial 71, [28, 48, 86], ⟨37, true, (487541/1000000)⟩⟩, ⟨.polynomial 101, [48, 94, 47], ⟨45, false, (368361/1000000)⟩⟩, ⟨.polynomial 72, [16, 24, 80], ⟨14, true, (119313/200000)⟩⟩, ⟨.polynomial 30, [11, 95, 57], ⟨48, true, (428863/1000000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (428863/1000000)⟩, ⟨14, true, (119313/200000)⟩, ⟨45, false, (368361/1000000)⟩, ⟨37, true, (487541/1000000)⟩, ⟨35, true, (318593/500000)⟩, ⟨34, true, (29529/50000)⟩, ⟨357, true, (51367/200000)⟩, ⟨257, true, (60919/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 102, [18, 10, 8], ⟨49, true, (541013/1000000)⟩⟩, ⟨.polynomial 73, [98, 27, 23], ⟨15, true, (259549/500000)⟩⟩, ⟨.polynomial 32, [33, 96, 16], ⟨234, true, (61959/125000)⟩⟩, ⟨.polynomial 74, [34, 18, 93], ⟨237, true, (215087/500000)⟩⟩, ⟨.polynomial 82, [61, 28, 86], ⟨124, true, (9994/15625)⟩⟩, ⟨.polynomial 92, [19, 96, 39], ⟨134, true, (37487/50000)⟩⟩, ⟨.polynomial 92, [73, 20, 97], ⟨146, false, (70159/125000)⟩⟩, ⟨.polynomial 94, [13, 69, 29], ⟨135, true, (186499/250000)⟩⟩]
def state68 : List Endpoint := [⟨135, true, (186499/250000)⟩, ⟨146, false, (70159/125000)⟩, ⟨134, true, (37487/50000)⟩, ⟨124, true, (9994/15625)⟩, ⟨237, true, (215087/500000)⟩, ⟨234, true, (61959/125000)⟩, ⟨15, true, (259549/500000)⟩, ⟨49, true, (541013/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [99, 98, 28], ⟨137, true, (359287/1000000)⟩⟩, ⟨.polynomial 37, [100, 97, 28], ⟨139, true, (410137/1000000)⟩⟩, ⟨.polynomial 38, [92, 65, 30], ⟨146, true, (87339/200000)⟩⟩, ⟨.polynomial 95, [66, 60], ⟨678, true, (20729/200000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (61959/125000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (259549/500000)⟩⟩, ⟨.polynomial 97, [8], ⟨145, false, (12513/50000)⟩⟩, ⟨.polynomial 42, [7], ⟨345, false, (63501/250000)⟩⟩]
def state69 : List Endpoint := [⟨345, false, (63501/250000)⟩, ⟨145, false, (12513/50000)⟩, ⟨13, true, (259549/500000)⟩, ⟨123, true, (61959/125000)⟩, ⟨678, true, (20729/200000)⟩, ⟨146, true, (87339/200000)⟩, ⟨139, true, (410137/1000000)⟩, ⟨137, true, (359287/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨345, false, (63501/250000)⟩, ⟨145, false, (12513/50000)⟩, ⟨13, true, (259549/500000)⟩, ⟨123, true, (61959/125000)⟩, ⟨678, true, (20729/200000)⟩, ⟨146, true, (87339/200000)⟩, ⟨139, true, (410137/1000000)⟩, ⟨137, true, (359287/1000000)⟩, ⟨135, true, (186499/250000)⟩, ⟨146, false, (70159/125000)⟩, ⟨134, true, (37487/50000)⟩, ⟨124, true, (9994/15625)⟩, ⟨237, true, (215087/500000)⟩, ⟨49, true, (541013/1000000)⟩, ⟨48, true, (428863/1000000)⟩, ⟨14, true, (119313/200000)⟩, ⟨45, false, (368361/1000000)⟩, ⟨37, true, (487541/1000000)⟩, ⟨35, true, (318593/500000)⟩, ⟨34, true, (29529/50000)⟩, ⟨357, true, (51367/200000)⟩, ⟨257, true, (60919/500000)⟩, ⟨479, true, (25063/200000)⟩, ⟨279, true, (194803/1000000)⟩, ⟨79, true, (206179/1000000)⟩, ⟨46, true, (170611/1000000)⟩, ⟨346, true, (222223/1000000)⟩, ⟨256, true, (32051/200000)⟩, ⟨69, true, (14477/40000)⟩, ⟨47, true, (209519/1000000)⟩, ⟨167, true, (173287/1000000)⟩, ⟨589, true, (15691/62500)⟩, ⟨157, true, (33013/250000)⟩, ⟨126, true, (153343/500000)⟩, ⟨17, true, (147023/500000)⟩, ⟨45, true, (93473/500000)⟩, ⟨148, true, (302811/1000000)⟩, ⟨245, true, (175007/1000000)⟩, ⟨358, true, (51173/500000)⟩, ⟨236, true, (180449/1000000)⟩, ⟨36, true, (98873/500000)⟩, ⟨569, true, (352609/1000000)⟩, ⟨58, true, (513451/1000000)⟩, ⟨27, true, (127811/1000000)⟩, ⟨67, true, (39359/200000)⟩, ⟨478, true, (45951/250000)⟩, ⟨26, true, (20413/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (81589599/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 57, 64, 68, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 26, 25, 40, 80, 20, 68], ⟨567, true, (25429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 74, 45, 41, 15, 76, 46], ⟨468, true, (169043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [60, 73, 30, 42, 37, 78, 68], ⟨456, true, (116903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [61, 74, 31, 43, 45, 41, 34], ⟨568, true, (184093/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [61, 69, 38, 33, 6, 54], ⟨137, false, (460243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 37, 39, 85, 89, 42, 16], ⟨247, true, (240843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 38, 40, 86, 52, 33, 39], ⟨267, true, (156823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 39, 41, 87, 26, 83, 17], ⟨347, true, (152601/500000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (152601/500000)⟩, ⟨267, true, (156823/1000000)⟩, ⟨247, true, (240843/1000000)⟩, ⟨137, false, (460243/1000000)⟩, ⟨568, true, (184093/1000000)⟩, ⟨456, true, (116903/1000000)⟩, ⟨468, true, (169043/1000000)⟩, ⟨567, true, (25429/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 40, 42, 88, 33, 5, 13], ⟨467, true, (172711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 41, 43, 89, 23, 76, 45], ⟨478, true, (47441/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 36, 87, 49, 93, 28, 45], ⟨56, true, (245409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 37, 88, 50, 54, 28, 40], ⟨67, true, (5021/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [62, 77, 19, 4, 31, 69], ⟨47, false, (30177/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [63, 78, 20, 5, 15, 28], ⟨17, true, (149809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [64, 79, 21, 6, 17, 25], ⟨127, true, (15739/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [65, 80, 22, 7, 65], ⟨347, false, (26513/62500)⟩⟩]
def state71 : List Endpoint := [⟨347, false, (26513/62500)⟩, ⟨127, true, (15739/50000)⟩, ⟨17, true, (149809/500000)⟩, ⟨47, false, (30177/100000)⟩, ⟨67, true, (5021/25000)⟩, ⟨56, true, (245409/1000000)⟩, ⟨478, true, (47441/250000)⟩, ⟨467, true, (172711/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [66, 81, 23, 8, 92, 64], ⟨357, false, (373581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [67, 82, 24, 9, 17, 18], ⟨457, false, (148581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [68, 83, 25, 10, 67, 65], ⟨478, false, (398923/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 51, 26, 39, 104, 102, 101], ⟨27, true, (128023/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [15, 50, 93, 94, 22, 37], ⟨36, true, (12713/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [16, 51, 94, 95, 24, 33], ⟨236, true, (187083/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [17, 52, 95, 96, 30, 42], ⟨356, true, (202639/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 53, 14, 88, 89, 87, 64], ⟨579, true, (27203/200000)⟩⟩]
def state72 : List Endpoint := [⟨579, true, (27203/200000)⟩, ⟨356, true, (202639/1000000)⟩, ⟨236, true, (187083/1000000)⟩, ⟨36, true, (12713/62500)⟩, ⟨27, true, (128023/1000000)⟩, ⟨478, false, (398923/1000000)⟩, ⟨457, false, (148581/1000000)⟩, ⟨357, false, (373581/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 98, [3, 49, 50], ⟨34, true, (298121/500000)⟩⟩, ⟨.polynomial 83, [4, 14, 2], ⟨35, true, (10179/15625)⟩⟩, ⟨.polynomial 43, [5, 14, 99], ⟨37, true, (15539/31250)⟩⟩, ⟨.polynomial 75, [6, 55, 98], ⟨39, true, (658333/1000000)⟩⟩, ⟨.polynomial 76, [57, 14, 93], ⟨14, true, (602137/1000000)⟩⟩, ⟨.polynomial 103, [54, 108, 27], ⟨48, true, (216327/500000)⟩⟩, ⟨.polynomial 44, [110, 16, 62], ⟨15, true, (52467/100000)⟩⟩, ⟨.polynomial 45, [20, 110, 27], ⟨58, true, (261251/500000)⟩⟩]
def state73 : List Endpoint := [⟨58, true, (261251/500000)⟩, ⟨15, true, (52467/100000)⟩, ⟨48, true, (216327/500000)⟩, ⟨14, true, (602137/1000000)⟩, ⟨39, true, (658333/1000000)⟩, ⟨37, true, (15539/31250)⟩, ⟨35, true, (10179/15625)⟩, ⟨34, true, (298121/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨58, true, (261251/500000)⟩, ⟨15, true, (52467/100000)⟩, ⟨48, true, (216327/500000)⟩, ⟨14, true, (602137/1000000)⟩, ⟨39, true, (658333/1000000)⟩, ⟨37, true, (15539/31250)⟩, ⟨35, true, (10179/15625)⟩, ⟨34, true, (298121/500000)⟩, ⟨579, true, (27203/200000)⟩, ⟨236, true, (187083/1000000)⟩, ⟨27, true, (128023/1000000)⟩, ⟨478, false, (398923/1000000)⟩, ⟨457, false, (148581/1000000)⟩, ⟨357, false, (373581/1000000)⟩, ⟨347, false, (26513/62500)⟩, ⟨127, true, (15739/50000)⟩, ⟨47, false, (30177/100000)⟩, ⟨67, true, (5021/25000)⟩, ⟨56, true, (245409/1000000)⟩, ⟨478, true, (47441/250000)⟩, ⟨467, true, (172711/1000000)⟩, ⟨347, true, (152601/500000)⟩, ⟨267, true, (156823/1000000)⟩, ⟨247, true, (240843/1000000)⟩, ⟨137, false, (460243/1000000)⟩, ⟨456, true, (116903/1000000)⟩, ⟨468, true, (169043/1000000)⟩, ⟨567, true, (25429/200000)⟩, ⟨13, true, (259549/500000)⟩, ⟨123, true, (61959/125000)⟩, ⟨678, true, (20729/200000)⟩, ⟨139, true, (410137/1000000)⟩, ⟨137, true, (359287/1000000)⟩, ⟨146, false, (70159/125000)⟩, ⟨49, true, (541013/1000000)⟩, ⟨45, false, (368361/1000000)⟩, ⟨357, true, (51367/200000)⟩, ⟨257, true, (60919/500000)⟩, ⟨479, true, (25063/200000)⟩, ⟨279, true, (194803/1000000)⟩, ⟨79, true, (206179/1000000)⟩, ⟨346, true, (222223/1000000)⟩, ⟨167, true, (173287/1000000)⟩, ⟨157, true, (33013/250000)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 38, 39, 41, 45, 48, 52, 53, 54, 55, 56, 58, 62, 64, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 46, [76, 40, 8], ⟨59, true, (217597/500000)⟩⟩, ⟨.polynomial 47, [18, 76, 31], ⟨78, true, (79497/200000)⟩⟩, ⟨.polynomial 0, [11, 75, 43], ⟨234, true, (251153/500000)⟩⟩, ⟨.polynomial 48, [12, 25, 72], ⟨237, true, (218453/500000)⟩⟩, ⟨.polynomial 78, [27, 19, 65], ⟨124, true, (648623/1000000)⟩⟩, ⟨.polynomial 50, [28, 44, 43], ⟨249, true, (560961/1000000)⟩⟩, ⟨.polynomial 51, [43, 45, 14], ⟨259, true, (28291/62500)⟩⟩, ⟨.polynomial 1, [28, 39, 68], ⟨134, true, (757489/1000000)⟩⟩]
def state74 : List Endpoint := [⟨134, true, (757489/1000000)⟩, ⟨259, true, (28291/62500)⟩, ⟨249, true, (560961/1000000)⟩, ⟨124, true, (648623/1000000)⟩, ⟨237, true, (218453/500000)⟩, ⟨234, true, (251153/500000)⟩, ⟨78, true, (79497/200000)⟩, ⟨59, true, (217597/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 2, [29, 74, 46], ⟨349, true, (523517/1000000)⟩⟩, ⟨.polynomial 84, [45, 41, 52], ⟨135, true, (374087/500000)⟩⟩, ⟨.polynomial 52, [46, 76, 18], ⟨359, true, (9717/20000)⟩⟩, ⟨.polynomial 53, [72, 31, 53], ⟨146, true, (219499/500000)⟩⟩, ⟨.polynomial 54, [39, 20, 71], ⟨569, true, (1113/3125)⟩⟩, ⟨.polynomial 56, [41, 82, 18, 83, 37], ⟨36, true, (20537/100000)⟩⟩, ⟨.polynomial 57, [43, 85, 88, 6, 64], ⟨138, true, (22073/125000)⟩⟩, ⟨.polynomial 58, [44, 84, 11, 85, 39], ⟨236, true, (188443/1000000)⟩⟩]
def state75 : List Endpoint := [⟨236, true, (188443/1000000)⟩, ⟨138, true, (22073/125000)⟩, ⟨36, true, (20537/100000)⟩, ⟨569, true, (1113/3125)⟩, ⟨146, true, (219499/500000)⟩, ⟨359, true, (9717/20000)⟩, ⟨135, true, (374087/500000)⟩, ⟨349, true, (523517/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 59, [88, 1, 87, 6, 62], ⟨358, true, (52133/500000)⟩⟩, ⟨.polynomial 104, [19, 79, 51, 80, 52], ⟨489, true, (245821/1000000)⟩⟩, ⟨.polynomial 99, [15, 82, 41, 90, 32], ⟨245, true, (180241/1000000)⟩⟩, ⟨.polynomial 105, [25, 83, 95, 91, 32], ⟨45, true, (4823/25000)⟩⟩, ⟨.polynomial 79, [48, 81, 23, 52, 66], ⟨17, true, (150951/500000)⟩⟩, ⟨.polynomial 9, [50, 82, 16, 53, 67], ⟨127, true, (39809/125000)⟩⟩, ⟨.polynomial 11, [14, 82, 53, 87, 67], ⟨149, true, (27633/200000)⟩⟩, ⟨.polynomial 96, [59, 84, 55, 87, 37], ⟨157, true, (135073/1000000)⟩⟩]
def state76 : List Endpoint := [⟨157, true, (135073/1000000)⟩, ⟨149, true, (27633/200000)⟩, ⟨127, true, (39809/125000)⟩, ⟨17, true, (150951/500000)⟩, ⟨45, true, (4823/25000)⟩, ⟨245, true, (180241/1000000)⟩, ⟨489, true, (245821/1000000)⟩, ⟨358, true, (52133/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 106, [87, 64, 6, 100, 86, 22, 40], ⟨589, true, (52359/200000)⟩⟩, ⟨.polynomial 16, [95, 48, 94, 20, 57, 98, 75], ⟨167, true, (175963/1000000)⟩⟩, ⟨.polynomial 17, [96, 20, 93, 21, 57, 99, 76], ⟨169, true, (228237/1000000)⟩⟩, ⟨.polynomial 19, [7, 59, 91, 55, 103, 19, 72], ⟨47, true, (53633/250000)⟩⟩, ⟨.polynomial 63, [46, 59, 15, 56, 27, 98, 73], ⟨69, true, (371943/1000000)⟩⟩, ⟨.polynomial 20, [10, 99, 54, 58, 102, 19, 75], ⟨256, true, (164619/1000000)⟩⟩, ⟨.polynomial 64, [103, 62, 50, 59, 53, 100, 76], ⟨267, true, (161347/1000000)⟩⟩, ⟨.polynomial 65, [1, 62, 18, 60, 24, 101, 76], ⟨269, true, (326473/1000000)⟩⟩]
def state77 : List Endpoint := [⟨269, true, (326473/1000000)⟩, ⟨267, true, (161347/1000000)⟩, ⟨256, true, (164619/1000000)⟩, ⟨69, true, (371943/1000000)⟩, ⟨47, true, (53633/250000)⟩, ⟨169, true, (228237/1000000)⟩, ⟨167, true, (175963/1000000)⟩, ⟨589, true, (52359/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 88, [35, 101, 93, 18, 4, 102, 83], ⟨346, true, (227899/1000000)⟩⟩, ⟨.polynomial 89, [34, 102, 9, 19, 109, 103, 84], ⟨356, true, (102121/500000)⟩⟩, ⟨.polynomial 67, [114, 101, 107, 38, 78, 25, 82], ⟨46, true, (5441/31250)⟩⟩, ⟨.polynomial 90, [40, 12, 101, 38, 39, 96, 81], ⟨79, true, (53031/250000)⟩⟩, ⟨.polynomial 108, [5, 13, 95, 31, 4, 97, 69], ⟨279, true, (100643/500000)⟩⟩, ⟨.polynomial 69, [97, 58, 68, 101, 26, 98, 82], ⟨479, true, (127451/1000000)⟩⟩, ⟨.polynomial 107, [119, 14, 67, 114, 116, 74, 94], ⟨257, true, (12507/100000)⟩⟩, ⟨.polynomial 100, [46, 15, 31, 115, 67, 103, 92], ⟨357, true, (16539/62500)⟩⟩]
def state78 : List Endpoint := [⟨357, true, (16539/62500)⟩, ⟨257, true, (12507/100000)⟩, ⟨479, true, (127451/1000000)⟩, ⟨279, true, (100643/500000)⟩, ⟨79, true, (53031/250000)⟩, ⟨46, true, (5441/31250)⟩, ⟨356, true, (102121/500000)⟩, ⟨346, true, (227899/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨357, true, (16539/62500)⟩, ⟨257, true, (12507/100000)⟩, ⟨479, true, (127451/1000000)⟩, ⟨279, true, (100643/500000)⟩, ⟨79, true, (53031/250000)⟩, ⟨46, true, (5441/31250)⟩, ⟨356, true, (102121/500000)⟩, ⟨346, true, (227899/1000000)⟩, ⟨267, true, (161347/1000000)⟩, ⟨256, true, (164619/1000000)⟩, ⟨69, true, (371943/1000000)⟩, ⟨47, true, (53633/250000)⟩, ⟨169, true, (228237/1000000)⟩, ⟨167, true, (175963/1000000)⟩, ⟨589, true, (52359/200000)⟩, ⟨157, true, (135073/1000000)⟩, ⟨127, true, (39809/125000)⟩, ⟨17, true, (150951/500000)⟩, ⟨45, true, (4823/25000)⟩, ⟨245, true, (180241/1000000)⟩, ⟨358, true, (52133/500000)⟩, ⟨236, true, (188443/1000000)⟩, ⟨36, true, (20537/100000)⟩, ⟨569, true, (1113/3125)⟩, ⟨146, true, (219499/500000)⟩, ⟨58, true, (261251/500000)⟩, ⟨27, true, (128023/1000000)⟩, ⟨478, false, (398923/1000000)⟩, ⟨457, false, (148581/1000000)⟩, ⟨47, false, (30177/100000)⟩, ⟨67, true, (5021/25000)⟩, ⟨56, true, (245409/1000000)⟩, ⟨478, true, (47441/250000)⟩, ⟨467, true, (172711/1000000)⟩, ⟨247, true, (240843/1000000)⟩, ⟨468, true, (169043/1000000)⟩, ⟨137, true, (359287/1000000)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 40, 50, 51, 52, 56, 57, 58, 59, 60, 63, 66, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 81, [22, 5, 7], ⟨34, true, (607381/1000000)⟩⟩, ⟨.polynomial 91, [23, 32, 7], ⟨35, true, (655021/1000000)⟩⟩, ⟨.polynomial 71, [24, 32, 64], ⟨37, true, (49921/100000)⟩⟩, ⟨.polynomial 101, [32, 72, 31], ⟨45, false, (357351/1000000)⟩⟩, ⟨.polynomial 72, [15, 21, 58], ⟨14, true, (304717/500000)⟩⟩, ⟨.polynomial 30, [10, 73, 40], ⟨48, true, (87231/200000)⟩⟩, ⟨.polynomial 102, [17, 10, 8], ⟨49, true, (554107/1000000)⟩⟩, ⟨.polynomial 73, [76, 24, 22], ⟨15, true, (21199/40000)⟩⟩]
def state79 : List Endpoint := [⟨15, true, (21199/40000)⟩, ⟨49, true, (554107/1000000)⟩, ⟨48, true, (87231/200000)⟩, ⟨14, true, (304717/500000)⟩, ⟨45, false, (357351/1000000)⟩, ⟨37, true, (49921/100000)⟩, ⟨35, true, (655021/1000000)⟩, ⟨34, true, (607381/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 32, [29, 74, 15], ⟨234, true, (254671/500000)⟩⟩, ⟨.polynomial 74, [30, 17, 71], ⟨237, true, (44279/100000)⟩⟩, ⟨.polynomial 82, [44, 26, 64], ⟨124, true, (130463/200000)⟩⟩, ⟨.polynomial 92, [18, 74, 35], ⟨134, true, (759897/1000000)⟩⟩, ⟨.polynomial 92, [51, 19, 75], ⟨146, false, (138899/250000)⟩⟩, ⟨.polynomial 94, [13, 49, 28], ⟨135, true, (94873/125000)⟩⟩, ⟨.polynomial 36, [77, 76, 27], ⟨137, true, (361963/1000000)⟩⟩, ⟨.polynomial 37, [78, 75, 27], ⟨139, true, (414237/1000000)⟩⟩]
def state80 : List Endpoint := [⟨139, true, (414237/1000000)⟩, ⟨137, true, (361963/1000000)⟩, ⟨135, true, (94873/125000)⟩, ⟨146, false, (138899/250000)⟩, ⟨134, true, (759897/1000000)⟩, ⟨124, true, (130463/200000)⟩, ⟨237, true, (44279/100000)⟩, ⟨234, true, (254671/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 38, [70, 49, 29], ⟨146, true, (220837/500000)⟩⟩, ⟨.polynomial 95, [50, 44], ⟨678, true, (105361/1000000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (254671/500000)⟩⟩, ⟨.polynomial 41, [11], ⟨13, true, (21199/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 27, 25, 42, 89, 20, 77], ⟨567, true, (64751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [69, 83, 51, 43, 15, 85, 53], ⟨468, true, (86527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [69, 82, 32, 44, 40, 87, 77], ⟨456, true, (117943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [70, 83, 33, 45, 48, 43, 37], ⟨568, true, (95187/500000)⟩⟩]
def state81 : List Endpoint := [⟨568, true, (95187/500000)⟩, ⟨456, true, (117943/1000000)⟩, ⟨468, true, (86527/500000)⟩, ⟨567, true, (64751/500000)⟩, ⟨13, true, (21199/40000)⟩, ⟨123, true, (254671/500000)⟩, ⟨678, true, (105361/1000000)⟩, ⟨146, true, (220837/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [70, 78, 41, 35, 4, 63], ⟨137, false, (90613/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 40, 42, 94, 98, 44, 14], ⟨247, true, (245397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 41, 43, 95, 25, 91, 14], ⟨347, true, (31221/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 42, 44, 96, 32, 4, 10], ⟨467, true, (35011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 35, 94, 49, 100, 26, 46], ⟨56, true, (249731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 36, 95, 50, 55, 26, 40], ⟨67, true, (205027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [69, 13, 93, 37, 95, 68], ⟨356, false, (82179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [70, 85, 16, 4, 30, 77], ⟨47, false, (37211/125000)⟩⟩]
def state82 : List Endpoint := [⟨47, false, (37211/125000)⟩, ⟨356, false, (82179/250000)⟩, ⟨67, true, (205027/1000000)⟩, ⟨56, true, (249731/1000000)⟩, ⟨467, true, (35011/200000)⟩, ⟨347, true, (31221/100000)⟩, ⟨247, true, (245397/1000000)⟩, ⟨137, false, (90613/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [71, 86, 17, 5, 12, 27], ⟨17, true, (76977/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [72, 87, 18, 6, 14, 22], ⟨127, true, (323427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [73, 88, 19, 7, 73], ⟨347, false, (105383/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [74, 89, 20, 8, 100, 73], ⟨357, false, (11579/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [74, 51, 21, 36, 110, 108, 107], ⟨27, true, (32071/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 50, 99, 100, 17, 34], ⟨36, true, (211259/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 51, 100, 101, 19, 28], ⟨236, true, (97721/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 52, 101, 102, 25, 39], ⟨356, true, (105057/500000)⟩⟩]
def state83 : List Endpoint := [⟨356, true, (105057/500000)⟩, ⟨236, true, (97721/500000)⟩, ⟨36, true, (211259/1000000)⟩, ⟨27, true, (32071/250000)⟩, ⟨357, false, (11579/31250)⟩, ⟨347, false, (105383/250000)⟩, ⟨127, true, (323427/1000000)⟩, ⟨17, true, (76977/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨356, true, (105057/500000)⟩, ⟨236, true, (97721/500000)⟩, ⟨36, true, (211259/1000000)⟩, ⟨27, true, (32071/250000)⟩, ⟨357, false, (11579/31250)⟩, ⟨347, false, (105383/250000)⟩, ⟨127, true, (323427/1000000)⟩, ⟨17, true, (76977/250000)⟩, ⟨47, false, (37211/125000)⟩, ⟨356, false, (82179/250000)⟩, ⟨67, true, (205027/1000000)⟩, ⟨56, true, (249731/1000000)⟩, ⟨467, true, (35011/200000)⟩, ⟨347, true, (31221/100000)⟩, ⟨247, true, (245397/1000000)⟩, ⟨137, false, (90613/200000)⟩, ⟨568, true, (95187/500000)⟩, ⟨456, true, (117943/1000000)⟩, ⟨468, true, (86527/500000)⟩, ⟨567, true, (64751/500000)⟩, ⟨13, true, (21199/40000)⟩, ⟨123, true, (254671/500000)⟩, ⟨678, true, (105361/1000000)⟩, ⟨139, true, (414237/1000000)⟩, ⟨137, true, (361963/1000000)⟩, ⟨146, false, (138899/250000)⟩, ⟨49, true, (554107/1000000)⟩, ⟨45, false, (357351/1000000)⟩, ⟨357, true, (16539/62500)⟩, ⟨257, true, (12507/100000)⟩, ⟨479, true, (127451/1000000)⟩, ⟨279, true, (100643/500000)⟩, ⟨79, true, (53031/250000)⟩, ⟨46, true, (5441/31250)⟩, ⟨346, true, (227899/1000000)⟩, ⟨267, true, (161347/1000000)⟩, ⟨256, true, (164619/1000000)⟩, ⟨69, true, (371943/1000000)⟩, ⟨47, true, (53633/250000)⟩, ⟨167, true, (175963/1000000)⟩, ⟨157, true, (135073/1000000)⟩, ⟨569, true, (1113/3125)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 33, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 55, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 39, 12, 58, 59, 57, 41], ⟨579, true, (137049/1000000)⟩⟩, ⟨.polynomial 98, [3, 34, 35], ⟨34, true, (61327/100000)⟩⟩, ⟨.polynomial 83, [4, 13, 2], ⟨35, true, (10486/15625)⟩⟩, ⟨.polynomial 43, [5, 13, 69], ⟨37, true, (254643/500000)⟩⟩, ⟨.polynomial 75, [6, 41, 68], ⟨39, true, (338101/500000)⟩⟩, ⟨.polynomial 76, [43, 12, 63], ⟨14, true, (7693/12500)⟩⟩, ⟨.polynomial 103, [39, 78, 24], ⟨48, true, (220083/500000)⟩⟩, ⟨.polynomial 44, [80, 14, 47], ⟨15, true, (535981/1000000)⟩⟩]
def state84 : List Endpoint := [⟨15, true, (535981/1000000)⟩, ⟨48, true, (220083/500000)⟩, ⟨14, true, (7693/12500)⟩, ⟨39, true, (338101/500000)⟩, ⟨37, true, (254643/500000)⟩, ⟨35, true, (10486/15625)⟩, ⟨34, true, (61327/100000)⟩, ⟨579, true, (137049/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 45, [19, 80, 24], ⟨58, true, (106621/200000)⟩⟩, ⟨.polynomial 46, [82, 41, 8], ⟨59, true, (442173/1000000)⟩⟩, ⟨.polynomial 47, [20, 82, 32], ⟨78, true, (100847/250000)⟩⟩, ⟨.polynomial 0, [12, 81, 45], ⟨234, true, (516341/1000000)⟩⟩, ⟨.polynomial 109, [13, 48, 12], ⟨235, true, (22807/40000)⟩⟩, ⟨.polynomial 48, [14, 48, 79], ⟨237, true, (449789/1000000)⟩⟩, ⟨.polynomial 78, [28, 20, 72], ⟨124, true, (10341/15625)⟩⟩, ⟨.polynomial 50, [29, 46, 45], ⟨249, true, (287067/500000)⟩⟩]
def state85 : List Endpoint := [⟨249, true, (287067/500000)⟩, ⟨124, true, (10341/15625)⟩, ⟨237, true, (449789/1000000)⟩, ⟨235, true, (22807/40000)⟩, ⟨234, true, (516341/1000000)⟩, ⟨78, true, (100847/250000)⟩, ⟨59, true, (442173/1000000)⟩, ⟨58, true, (106621/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 110, [45, 22, 56], ⟨125, true, (58357/100000)⟩⟩, ⟨.polynomial 51, [46, 48, 16], ⟨259, true, (92681/200000)⟩⟩, ⟨.polynomial 1, [31, 42, 76], ⟨134, true, (767173/1000000)⟩⟩, ⟨.polynomial 2, [32, 82, 49], ⟨349, true, (532661/1000000)⟩⟩, ⟨.polynomial 84, [48, 44, 60], ⟨135, true, (38083/50000)⟩⟩, ⟨.polynomial 52, [49, 84, 20], ⟨359, true, (494673/1000000)⟩⟩, ⟨.polynomial 53, [80, 34, 61], ⟨146, true, (222009/500000)⟩⟩, ⟨.polynomial 54, [42, 22, 79], ⟨569, true, (359551/1000000)⟩⟩]
def state86 : List Endpoint := [⟨569, true, (359551/1000000)⟩, ⟨146, true, (222009/500000)⟩, ⟨359, true, (494673/1000000)⟩, ⟨135, true, (38083/50000)⟩, ⟨349, true, (532661/1000000)⟩, ⟨134, true, (767173/1000000)⟩, ⟨259, true, (92681/200000)⟩, ⟨125, true, (58357/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 56, [44, 90, 20, 91, 39], ⟨36, true, (213327/1000000)⟩⟩, ⟨.polynomial 57, [46, 93, 96, 6, 73], ⟨138, true, (1439/8000)⟩⟩, ⟨.polynomial 58, [47, 92, 12, 93, 41], ⟨236, true, (196879/1000000)⟩⟩, ⟨.polynomial 59, [96, 1, 95, 6, 71], ⟨358, true, (106161/1000000)⟩⟩, ⟨.polynomial 104, [21, 87, 54, 88, 55], ⟨489, true, (258757/1000000)⟩⟩, ⟨.polynomial 99, [17, 90, 43, 98, 34], ⟨245, true, (23227/125000)⟩⟩, ⟨.polynomial 105, [27, 91, 103, 99, 34], ⟨45, true, (199441/1000000)⟩⟩, ⟨.polynomial 79, [51, 89, 25, 55, 75], ⟨17, true, (310389/1000000)⟩⟩]
def state87 : List Endpoint := [⟨17, true, (310389/1000000)⟩, ⟨45, true, (199441/1000000)⟩, ⟨245, true, (23227/125000)⟩, ⟨489, true, (258757/1000000)⟩, ⟨358, true, (106161/1000000)⟩, ⟨236, true, (196879/1000000)⟩, ⟨138, true, (1439/8000)⟩, ⟨36, true, (213327/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 9, [53, 90, 17, 56, 76], ⟨127, true, (163677/500000)⟩⟩, ⟨.polynomial 96, [61, 91, 57, 94, 38], ⟨157, true, (432/3125)⟩⟩, ⟨.polynomial 106, [94, 66, 5, 107, 93, 23, 42], ⟨589, true, (34141/125000)⟩⟩, ⟨.polynomial 16, [102, 49, 101, 20, 59, 105, 83], ⟨167, true, (89421/500000)⟩⟩, ⟨.polynomial 17, [103, 20, 100, 21, 59, 106, 84], ⟨169, true, (232531/1000000)⟩⟩, ⟨.polynomial 19, [6, 61, 98, 57, 110, 18, 80], ⟨47, true, (43999/200000)⟩⟩, ⟨.polynomial 63, [49, 61, 14, 58, 28, 105, 81], ⟨69, true, (47793/125000)⟩⟩, ⟨.polynomial 20, [9, 106, 56, 60, 109, 18, 83], ⟨256, true, (169069/1000000)⟩⟩]
def state88 : List Endpoint := [⟨256, true, (169069/1000000)⟩, ⟨69, true, (47793/125000)⟩, ⟨47, true, (43999/200000)⟩, ⟨169, true, (232531/1000000)⟩, ⟨167, true, (89421/500000)⟩, ⟨589, true, (34141/125000)⟩, ⟨157, true, (432/3125)⟩, ⟨127, true, (163677/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨256, true, (169069/1000000)⟩, ⟨69, true, (47793/125000)⟩, ⟨47, true, (43999/200000)⟩, ⟨169, true, (232531/1000000)⟩, ⟨167, true, (89421/500000)⟩, ⟨589, true, (34141/125000)⟩, ⟨157, true, (432/3125)⟩, ⟨127, true, (163677/500000)⟩, ⟨17, true, (310389/1000000)⟩, ⟨45, true, (199441/1000000)⟩, ⟨245, true, (23227/125000)⟩, ⟨358, true, (106161/1000000)⟩, ⟨236, true, (196879/1000000)⟩, ⟨36, true, (213327/1000000)⟩, ⟨569, true, (359551/1000000)⟩, ⟨146, true, (222009/500000)⟩, ⟨359, true, (494673/1000000)⟩, ⟨349, true, (532661/1000000)⟩, ⟨134, true, (767173/1000000)⟩, ⟨259, true, (92681/200000)⟩, ⟨125, true, (58357/100000)⟩, ⟨235, true, (22807/40000)⟩, ⟨58, true, (106621/200000)⟩, ⟨15, true, (535981/1000000)⟩, ⟨14, true, (7693/12500)⟩, ⟨39, true, (338101/500000)⟩, ⟨35, true, (10486/15625)⟩, ⟨34, true, (61327/100000)⟩, ⟨579, true, (137049/1000000)⟩, ⟨27, true, (32071/250000)⟩, ⟨356, false, (82179/250000)⟩, ⟨67, true, (205027/1000000)⟩, ⟨56, true, (249731/1000000)⟩, ⟨467, true, (35011/200000)⟩, ⟨347, true, (31221/100000)⟩, ⟨247, true, (245397/1000000)⟩, ⟨468, true, (86527/500000)⟩, ⟨13, true, (21199/40000)⟩, ⟨123, true, (254671/500000)⟩, ⟨139, true, (414237/1000000)⟩, ⟨137, true, (361963/1000000)⟩, ⟨357, true, (16539/62500)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 27, 31, 32, 34, 35, 37, 38, 39, 43, 49, 50, 51, 52, 53, 54, 58, 60, 61, 63, 64, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 64, [70, 40, 33, 38, 35, 67, 44], ⟨267, true, (16617/100000)⟩⟩, ⟨.polynomial 65, [1, 40, 15, 39, 20, 68, 44], ⟨269, true, (84503/250000)⟩⟩, ⟨.polynomial 88, [26, 68, 60, 15, 4, 69, 51], ⟨346, true, (233857/1000000)⟩⟩, ⟨.polynomial 89, [26, 69, 9, 16, 76, 70, 52], ⟨356, true, (210961/1000000)⟩⟩, ⟨.polynomial 111, [10, 68, 32, 71, 61, 70, 34], ⟨179, true, (20839/200000)⟩⟩, ⟨.polynomial 67, [82, 69, 75, 30, 47, 22, 51], ⟨46, true, (88779/500000)⟩⟩, ⟨.polynomial 69, [63, 40, 45, 67, 22, 64, 49], ⟨479, true, (64783/500000)⟩⟩, ⟨.polynomial 107, [85, 13, 45, 80, 82, 48, 60], ⟨257, true, (6427/50000)⟩⟩]
def state89 : List Endpoint := [⟨257, true, (6427/50000)⟩, ⟨479, true, (64783/500000)⟩, ⟨46, true, (88779/500000)⟩, ⟨179, true, (20839/200000)⟩, ⟨356, true, (210961/1000000)⟩, ⟨346, true, (233857/1000000)⟩, ⟨269, true, (84503/250000)⟩, ⟨267, true, (16617/100000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 100, [35, 14, 26, 81, 45, 69, 59], ⟨357, true, (272797/1000000)⟩⟩, ⟨.polynomial 29, [35, 4, 32, 72, 46, 37, 52], ⟨79, true, (43903/200000)⟩⟩, ⟨.polynomial 112, [31, 5, 30, 73, 48, 38, 53], ⟨279, true, (209341/1000000)⟩⟩, ⟨.polynomial 81, [24, 5, 8], ⟨34, true, (312371/500000)⟩⟩, ⟨.polynomial 91, [25, 44, 8], ⟨35, true, (674019/1000000)⟩⟩, ⟨.polynomial 71, [26, 44, 79], ⟨37, true, (255677/500000)⟩⟩, ⟨.polynomial 72, [16, 22, 72], ⟨14, true, (77923/125000)⟩⟩, ⟨.polynomial 30, [9, 87, 51], ⟨48, true, (110903/250000)⟩⟩]
def state90 : List Endpoint := [⟨48, true, (110903/250000)⟩, ⟨14, true, (77923/125000)⟩, ⟨37, true, (255677/500000)⟩, ⟨35, true, (674019/1000000)⟩, ⟨34, true, (312371/500000)⟩, ⟨279, true, (209341/1000000)⟩, ⟨79, true, (43903/200000)⟩, ⟨357, true, (272797/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 73, [89, 24, 22], ⟨15, true, (541629/1000000)⟩⟩, ⟨.polynomial 32, [29, 87, 14], ⟨234, true, (65467/125000)⟩⟩, ⟨.polynomial 74, [30, 17, 84], ⟨237, true, (456049/1000000)⟩⟩, ⟨.polynomial 82, [54, 26, 77], ⟨124, true, (665751/1000000)⟩⟩, ⟨.polynomial 92, [17, 87, 35], ⟨134, true, (6167/8000)⟩⟩, ⟨.polynomial 94, [12, 61, 27], ⟨135, true, (773/1000)⟩⟩, ⟨.polynomial 36, [89, 88, 26], ⟨137, true, (182421/500000)⟩⟩, ⟨.polynomial 37, [90, 87, 26], ⟨139, true, (418531/1000000)⟩⟩]
def state91 : List Endpoint := [⟨139, true, (418531/1000000)⟩, ⟨137, true, (182421/500000)⟩, ⟨135, true, (773/1000)⟩, ⟨134, true, (6167/8000)⟩, ⟨124, true, (665751/1000000)⟩, ⟨237, true, (456049/1000000)⟩, ⟨234, true, (65467/125000)⟩, ⟨15, true, (541629/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 38, [82, 57, 28], ⟨146, true, (446897/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨123, true, (65467/125000)⟩⟩, ⟨.polynomial 41, [9], ⟨13, true, (541629/1000000)⟩⟩, ⟨.polynomial 97, [6], ⟨145, false, (1833/8000)⟩⟩, ⟨.polynomial 42, [6], ⟨345, false, (227/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 26, 23, 42, 102, 20, 90], ⟨567, true, (65999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 26, 62, 43, 14, 98, 90], ⟨468, true, (177387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [83, 95, 32, 44, 40, 100, 90], ⟨456, true, (5953/50000)⟩⟩]
def state92 : List Endpoint := [⟨456, true, (5953/50000)⟩, ⟨468, true, (177387/1000000)⟩, ⟨567, true, (65999/500000)⟩, ⟨345, false, (227/1000)⟩, ⟨145, false, (1833/8000)⟩, ⟨13, true, (541629/1000000)⟩, ⟨123, true, (65467/125000)⟩, ⟨146, true, (446897/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨456, true, (5953/50000)⟩, ⟨468, true, (177387/1000000)⟩, ⟨567, true, (65999/500000)⟩, ⟨345, false, (227/1000)⟩, ⟨145, false, (1833/8000)⟩, ⟨13, true, (541629/1000000)⟩, ⟨123, true, (65467/125000)⟩, ⟨146, true, (446897/1000000)⟩, ⟨139, true, (418531/1000000)⟩, ⟨137, true, (182421/500000)⟩, ⟨135, true, (773/1000)⟩, ⟨134, true, (6167/8000)⟩, ⟨124, true, (665751/1000000)⟩, ⟨237, true, (456049/1000000)⟩, ⟨15, true, (541629/1000000)⟩, ⟨14, true, (77923/125000)⟩, ⟨37, true, (255677/500000)⟩, ⟨35, true, (674019/1000000)⟩, ⟨34, true, (312371/500000)⟩, ⟨279, true, (209341/1000000)⟩, ⟨79, true, (43903/200000)⟩, ⟨357, true, (272797/1000000)⟩, ⟨257, true, (6427/50000)⟩, ⟨479, true, (64783/500000)⟩, ⟨46, true, (88779/500000)⟩, ⟨346, true, (233857/1000000)⟩, ⟨269, true, (84503/250000)⟩, ⟨267, true, (16617/100000)⟩, ⟨256, true, (169069/1000000)⟩, ⟨69, true, (47793/125000)⟩, ⟨47, true, (43999/200000)⟩, ⟨167, true, (89421/500000)⟩, ⟨589, true, (34141/125000)⟩, ⟨157, true, (432/3125)⟩, ⟨17, true, (310389/1000000)⟩, ⟨45, true, (199441/1000000)⟩, ⟨245, true, (23227/125000)⟩, ⟨358, true, (106161/1000000)⟩, ⟨236, true, (196879/1000000)⟩, ⟨36, true, (213327/1000000)⟩, ⟨569, true, (359551/1000000)⟩, ⟨58, true, (106621/200000)⟩, ⟨27, true, (32071/250000)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11242012329/63001000000)⟩, ⟨24, true, (696336291/3937562500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 54, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [53, 64, 29, 39, 41, 37, 32], ⟨568, true, (49299/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [53, 60, 35, 31, 6, 46], ⟨137, false, (222633/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 35, 36, 75, 79, 38, 14], ⟨247, true, (62489/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 36, 37, 76, 21, 72, 14], ⟨347, true, (63943/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 37, 38, 77, 28, 4, 11], ⟨467, true, (44377/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 30, 75, 43, 81, 22, 40], ⟨56, true, (127269/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 31, 76, 44, 48, 22, 36], ⟨67, true, (10481/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [52, 14, 74, 32, 76, 51], ⟨356, false, (323493/1000000)⟩⟩]
def state93 : List Endpoint := [⟨356, false, (323493/1000000)⟩, ⟨67, true, (10481/50000)⟩, ⟨56, true, (127269/500000)⟩, ⟨467, true, (44377/250000)⟩, ⟨347, true, (63943/200000)⟩, ⟨247, true, (62489/250000)⟩, ⟨137, false, (222633/500000)⟩, ⟨568, true, (49299/250000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [53, 67, 17, 4, 26, 60], ⟨47, false, (293373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 68, 18, 5, 14, 24], ⟨17, true, (316953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 69, 19, 6, 16, 22], ⟨127, true, (33269/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [56, 70, 20, 7, 56], ⟨347, false, (418653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [57, 71, 21, 8, 81, 56], ⟨357, false, (367243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [57, 46, 22, 34, 16, 17], ⟨457, false, (133417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, true⟩, [58, 47, 23, 35, 59, 76], ⟨147, false, (93723/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [13, 46, 81, 82, 20, 31], ⟨36, true, (21993/100000)⟩⟩]
def state94 : List Endpoint := [⟨36, true, (21993/100000)⟩, ⟨147, false, (93723/500000)⟩, ⟨457, false, (133417/1000000)⟩, ⟨357, false, (367243/1000000)⟩, ⟨347, false, (418653/1000000)⟩, ⟨127, true, (33269/100000)⟩, ⟨17, true, (316953/1000000)⟩, ⟨47, false, (293373/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [14, 47, 82, 83, 72, 31, 46], ⟨46, false, (37563/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [15, 48, 83, 84, 72, 31, 90], ⟨56, false, (377807/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [16, 49, 84, 85, 24, 31], ⟨236, true, (204641/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [17, 50, 85, 86, 67, 65], ⟨126, false, (241647/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [18, 51, 86, 87, 30, 41], ⟨356, true, (218429/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [19, 52, 87, 88, 66, 6], ⟨146, false, (549509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 53, 17, 81, 82, 80, 62], ⟨579, true, (138111/1000000)⟩⟩, ⟨.polynomial 98, [7, 47, 48], ⟨34, true, (126269/200000)⟩⟩]
def state95 : List Endpoint := [⟨34, true, (126269/200000)⟩, ⟨579, true, (138111/1000000)⟩, ⟨146, false, (549509/1000000)⟩, ⟨356, true, (218429/1000000)⟩, ⟨126, false, (241647/500000)⟩, ⟨236, true, (204641/1000000)⟩, ⟨56, false, (377807/1000000)⟩, ⟨46, false, (37563/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨34, true, (126269/200000)⟩, ⟨579, true, (138111/1000000)⟩, ⟨356, true, (218429/1000000)⟩, ⟨126, false, (241647/500000)⟩, ⟨236, true, (204641/1000000)⟩, ⟨56, false, (377807/1000000)⟩, ⟨46, false, (37563/125000)⟩, ⟨36, true, (21993/100000)⟩, ⟨457, false, (133417/1000000)⟩, ⟨357, false, (367243/1000000)⟩, ⟨347, false, (418653/1000000)⟩, ⟨127, true, (33269/100000)⟩, ⟨17, true, (316953/1000000)⟩, ⟨47, false, (293373/1000000)⟩, ⟨356, false, (323493/1000000)⟩, ⟨67, true, (10481/50000)⟩, ⟨56, true, (127269/500000)⟩, ⟨467, true, (44377/250000)⟩, ⟨347, true, (63943/200000)⟩, ⟨247, true, (62489/250000)⟩, ⟨137, false, (222633/500000)⟩, ⟨568, true, (49299/250000)⟩, ⟨456, true, (5953/50000)⟩, ⟨468, true, (177387/1000000)⟩, ⟨567, true, (65999/500000)⟩, ⟨13, true, (541629/1000000)⟩, ⟨123, true, (65467/125000)⟩, ⟨139, true, (418531/1000000)⟩, ⟨137, true, (182421/500000)⟩, ⟨279, true, (209341/1000000)⟩, ⟨79, true, (43903/200000)⟩, ⟨357, true, (272797/1000000)⟩, ⟨257, true, (6427/50000)⟩, ⟨479, true, (64783/500000)⟩, ⟨269, true, (84503/250000)⟩, ⟨267, true, (16617/100000)⟩, ⟨256, true, (169069/1000000)⟩, ⟨69, true, (47793/125000)⟩, ⟨47, true, (43999/200000)⟩, ⟨167, true, (89421/500000)⟩, ⟨157, true, (432/3125)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 83, [7, 16, 2], ⟨35, true, (692897/1000000)⟩⟩, ⟨.polynomial 43, [8, 16, 61], ⟨37, true, (10451/20000)⟩⟩, ⟨.polynomial 75, [9, 39, 60], ⟨39, true, (347637/500000)⟩⟩, ⟨.polynomial 76, [41, 15, 56], ⟨14, true, (157487/250000)⟩⟩, ⟨.polynomial 44, [71, 16, 44], ⟨15, true, (548193/1000000)⟩⟩, ⟨.polynomial 46, [72, 35, 6], ⟨59, true, (225313/500000)⟩⟩, ⟨.polynomial 109, [10, 42, 8], ⟨235, true, (592139/1000000)⟩⟩, ⟨.polynomial 48, [11, 42, 67], ⟨237, true, (463811/1000000)⟩⟩]
def state96 : List Endpoint := [⟨237, true, (463811/1000000)⟩, ⟨235, true, (592139/1000000)⟩, ⟨59, true, (225313/500000)⟩, ⟨15, true, (548193/1000000)⟩, ⟨14, true, (157487/250000)⟩, ⟨39, true, (347637/500000)⟩, ⟨37, true, (10451/20000)⟩, ⟨35, true, (692897/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 77, [12, 42, 66], ⟨239, true, (635653/1000000)⟩⟩, ⟨.polynomial 78, [28, 20, 62], ⟨124, true, (337823/500000)⟩⟩, ⟨.polynomial 50, [29, 39, 43], ⟨249, true, (588863/1000000)⟩⟩, ⟨.polynomial 51, [43, 40, 12], ⟨259, true, (59499/125000)⟩⟩, ⟨.polynomial 1, [30, 40, 65], ⟨134, true, (777557/1000000)⟩⟩, ⟨.polynomial 2, [31, 70, 46], ⟨349, true, (542281/1000000)⟩⟩, ⟨.polynomial 84, [45, 42, 54], ⟨135, true, (775879/1000000)⟩⟩, ⟨.polynomial 52, [46, 72, 16], ⟨359, true, (125977/250000)⟩⟩]
def state97 : List Endpoint := [⟨359, true, (125977/250000)⟩, ⟨135, true, (775879/1000000)⟩, ⟨349, true, (542281/1000000)⟩, ⟨134, true, (777557/1000000)⟩, ⟨259, true, (59499/125000)⟩, ⟨249, true, (588863/1000000)⟩, ⟨124, true, (337823/500000)⟩, ⟨239, true, (635653/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 53, [69, 33, 55], ⟨146, true, (8987/20000)⟩⟩, ⟨.polynomial 54, [41, 18, 68], ⟨569, true, (363109/1000000)⟩⟩, ⟨.polynomial 113, [88, 14, 87, 18, 68], ⟨24, true, (17773/100000)⟩⟩, ⟨.polynomial 56, [44, 79, 17, 80, 39], ⟨36, true, (55567/250000)⟩⟩, ⟨.polynomial 57, [46, 82, 85, 7, 65], ⟨138, true, (91683/500000)⟩⟩, ⟨.polynomial 58, [47, 81, 13, 82, 41], ⟨236, true, (103131/500000)⟩⟩, ⟨.polynomial 59, [85, 1, 84, 7, 65], ⟨358, true, (54081/500000)⟩⟩, ⟨.polynomial 7, [8, 83, 54, 84, 43], ⟨356, true, (21903/100000)⟩⟩]
def state98 : List Endpoint := [⟨356, true, (21903/100000)⟩, ⟨358, true, (54081/500000)⟩, ⟨236, true, (103131/500000)⟩, ⟨138, true, (91683/500000)⟩, ⟨36, true, (55567/250000)⟩, ⟨24, true, (17773/100000)⟩, ⟨569, true, (363109/1000000)⟩, ⟨146, true, (8987/20000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 114, [1, 82, 8, 83, 38], ⟨389, true, (87981/500000)⟩⟩, ⟨.polynomial 105, [24, 80, 92, 88, 34], ⟨45, true, (25843/125000)⟩⟩, ⟨.polynomial 115, [19, 81, 58, 89, 35], ⟨245, true, (193181/1000000)⟩⟩, ⟨.polynomial 116, [52, 10, 23, 88, 70], ⟨16, true, (68903/200000)⟩⟩, ⟨.polynomial 79, [53, 81, 24, 56, 71], ⟨17, true, (159843/500000)⟩⟩, ⟨.polynomial 117, [35, 32, 1, 93, 12], ⟨26, false, (125951/500000)⟩⟩, ⟨.polynomial 118, [89, 12, 88, 51, 44], ⟨689, true, (4027/25000)⟩⟩, ⟨.polynomial 96, [62, 84, 59, 86, 41], ⟨157, true, (28329/200000)⟩⟩]
def state99 : List Endpoint := [⟨157, true, (28329/200000)⟩, ⟨689, true, (4027/25000)⟩, ⟨26, false, (125951/500000)⟩, ⟨17, true, (159843/500000)⟩, ⟨16, true, (68903/200000)⟩, ⟨245, true, (193181/1000000)⟩, ⟨45, true, (25843/125000)⟩, ⟨389, true, (87981/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 14, [19, 99, 85, 31, 60, 6, 79], ⟨347, true, (321491/1000000)⟩⟩, ⟨.polynomial 16, [94, 52, 93, 23, 61, 97, 78], ⟨167, true, (90919/500000)⟩⟩, ⟨.polynomial 17, [95, 23, 92, 24, 61, 98, 79], ⟨169, true, (237159/1000000)⟩⟩, ⟨.polynomial 19, [9, 63, 90, 60, 102, 22, 77], ⟨47, true, (226029/1000000)⟩⟩, ⟨.polynomial 63, [52, 63, 18, 61, 30, 97, 78], ⟨69, true, (393739/1000000)⟩⟩, ⟨.polynomial 20, [10, 98, 59, 63, 101, 22, 80], ⟨256, true, (43491/250000)⟩⟩, ⟨.polynomial 119, [11, 66, 93, 64, 70, 25, 80], ⟨247, true, (250013/1000000)⟩⟩, ⟨.polynomial 64, [103, 67, 56, 65, 0, 100, 82], ⟨267, true, (85653/500000)⟩⟩]
def state100 : List Endpoint := [⟨267, true, (85653/500000)⟩, ⟨247, true, (250013/1000000)⟩, ⟨256, true, (43491/250000)⟩, ⟨69, true, (393739/1000000)⟩, ⟨47, true, (226029/1000000)⟩, ⟨169, true, (237159/1000000)⟩, ⟨167, true, (90919/500000)⟩, ⟨347, true, (321491/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨267, true, (85653/500000)⟩, ⟨256, true, (43491/250000)⟩, ⟨69, true, (393739/1000000)⟩, ⟨47, true, (226029/1000000)⟩, ⟨169, true, (237159/1000000)⟩, ⟨167, true, (90919/500000)⟩, ⟨347, true, (321491/1000000)⟩, ⟨157, true, (28329/200000)⟩, ⟨689, true, (4027/25000)⟩, ⟨26, false, (125951/500000)⟩, ⟨17, true, (159843/500000)⟩, ⟨16, true, (68903/200000)⟩, ⟨45, true, (25843/125000)⟩, ⟨389, true, (87981/500000)⟩, ⟨356, true, (21903/100000)⟩, ⟨236, true, (103131/500000)⟩, ⟨36, true, (55567/250000)⟩, ⟨24, true, (17773/100000)⟩, ⟨569, true, (363109/1000000)⟩, ⟨146, true, (8987/20000)⟩, ⟨359, true, (125977/250000)⟩, ⟨349, true, (542281/1000000)⟩, ⟨134, true, (777557/1000000)⟩, ⟨259, true, (59499/125000)⟩, ⟨239, true, (635653/1000000)⟩, ⟨15, true, (548193/1000000)⟩, ⟨14, true, (157487/250000)⟩, ⟨39, true, (347637/500000)⟩, ⟨35, true, (692897/1000000)⟩, ⟨34, true, (126269/200000)⟩, ⟨579, true, (138111/1000000)⟩, ⟨56, false, (377807/1000000)⟩, ⟨457, false, (133417/1000000)⟩, ⟨47, false, (293373/1000000)⟩, ⟨356, false, (323493/1000000)⟩, ⟨67, true, (10481/50000)⟩, ⟨56, true, (127269/500000)⟩, ⟨467, true, (44377/250000)⟩, ⟨468, true, (177387/1000000)⟩, ⟨13, true, (541629/1000000)⟩, ⟨123, true, (65467/125000)⟩, ⟨139, true, (418531/1000000)⟩, ⟨137, true, (182421/500000)⟩, ⟨26, true, (20413/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 26, 27, 28, 31, 35, 36, 37, 39, 40, 41, 45, 48, 53, 54, 55, 56, 57, 63, 65, 66, 67, 68, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 65, [1, 41, 18, 40, 23, 61, 44], ⟨269, true, (21909/62500)⟩⟩, ⟨.polynomial 88, [27, 61, 54, 17, 4, 62, 48], ⟨346, true, (15027/62500)⟩⟩, ⟨.polynomial 111, [9, 60, 32, 63, 54, 62, 36], ⟨179, true, (53581/500000)⟩⟩, ⟨.polynomial 67, [20, 61, 67, 30, 46, 24, 49], ⟨46, true, (181327/1000000)⟩⟩, ⟨.polynomial 120, [47, 17, 70, 28, 72, 62, 54], ⟨268, true, (25901/250000)⟩⟩, ⟨.polynomial 69, [57, 11, 46, 60, 25, 58, 49], ⟨479, true, (65993/500000)⟩⟩, ⟨.polynomial 100, [35, 13, 28, 73, 45, 61, 55], ⟨357, true, (70423/250000)⟩⟩, ⟨.polynomial 121, [26, 74, 18, 62, 3, 14, 56], ⟨567, true, (66079/500000)⟩⟩]
def state101 : List Endpoint := [⟨567, true, (66079/500000)⟩, ⟨357, true, (70423/250000)⟩, ⟨479, true, (65993/500000)⟩, ⟨268, true, (25901/250000)⟩, ⟨46, true, (181327/1000000)⟩, ⟨179, true, (53581/500000)⟩, ⟨346, true, (15027/62500)⟩, ⟨269, true, (21909/62500)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 29, [36, 5, 33, 65, 47, 38, 52], ⟨79, true, (114113/500000)⟩⟩, ⟨.polynomial 122, [18, 40, 10], ⟨25, false, (91149/200000)⟩⟩, ⟨.polynomial 81, [26, 6, 8], ⟨34, true, (644027/1000000)⟩⟩, ⟨.polynomial 91, [27, 47, 25], ⟨35, true, (173959/250000)⟩⟩, ⟨.polynomial 123, [51, 62, 53], ⟨19, true, (132739/1000000)⟩⟩, ⟨.polynomial 71, [29, 48, 73], ⟨37, true, (65611/125000)⟩⟩, ⟨.polynomial 124, [30, 16, 72], ⟨39, true, (709007/1000000)⟩⟩, ⟨.polynomial 101, [48, 82, 47], ⟨45, false, (33379/100000)⟩⟩]
def state102 : List Endpoint := [⟨45, false, (33379/100000)⟩, ⟨39, true, (709007/1000000)⟩, ⟨37, true, (65611/125000)⟩, ⟨19, true, (132739/1000000)⟩, ⟨35, true, (173959/250000)⟩, ⟨34, true, (644027/1000000)⟩, ⟨25, false, (91149/200000)⟩, ⟨79, true, (114113/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 72, [19, 26, 69], ⟨14, true, (127743/200000)⟩⟩, ⟨.polynomial 30, [13, 83, 55], ⟨48, true, (225857/500000)⟩⟩, ⟨.polynomial 73, [85, 28, 25], ⟨15, true, (554331/1000000)⟩⟩, ⟨.polynomial 125, [86, 10, 49], ⟨59, true, (459337/1000000)⟩⟩, ⟨.polynomial 126, [86, 22, 28], ⟨89, true, (647819/1000000)⟩⟩, ⟨.polynomial 32, [36, 85, 19], ⟨234, true, (269847/500000)⟩⟩, ⟨.polynomial 127, [62, 68, 63], ⟨129, true, (94639/500000)⟩⟩, ⟨.polynomial 74, [38, 23, 83], ⟨237, true, (58821/125000)⟩⟩]
def state103 : List Endpoint := [⟨237, true, (58821/125000)⟩, ⟨129, true, (94639/500000)⟩, ⟨234, true, (269847/500000)⟩, ⟨89, true, (647819/1000000)⟩, ⟨59, true, (459337/1000000)⟩, ⟨15, true, (554331/1000000)⟩, ⟨48, true, (225857/500000)⟩, ⟨14, true, (127743/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨237, true, (58821/125000)⟩, ⟨129, true, (94639/500000)⟩, ⟨234, true, (269847/500000)⟩, ⟨89, true, (647819/1000000)⟩, ⟨59, true, (459337/1000000)⟩, ⟨15, true, (554331/1000000)⟩, ⟨48, true, (225857/500000)⟩, ⟨14, true, (127743/200000)⟩, ⟨45, false, (33379/100000)⟩, ⟨39, true, (709007/1000000)⟩, ⟨37, true, (65611/125000)⟩, ⟨19, true, (132739/1000000)⟩, ⟨35, true, (173959/250000)⟩, ⟨34, true, (644027/1000000)⟩, ⟨25, false, (91149/200000)⟩, ⟨567, true, (66079/500000)⟩, ⟨357, true, (70423/250000)⟩, ⟨479, true, (65993/500000)⟩, ⟨268, true, (25901/250000)⟩, ⟨46, true, (181327/1000000)⟩, ⟨346, true, (15027/62500)⟩, ⟨269, true, (21909/62500)⟩, ⟨69, true, (393739/1000000)⟩, ⟨47, true, (226029/1000000)⟩, ⟨169, true, (237159/1000000)⟩, ⟨167, true, (90919/500000)⟩, ⟨157, true, (28329/200000)⟩, ⟨689, true, (4027/25000)⟩, ⟨17, true, (159843/500000)⟩, ⟨45, true, (25843/125000)⟩, ⟨236, true, (103131/500000)⟩, ⟨36, true, (55567/250000)⟩, ⟨146, true, (8987/20000)⟩, ⟨579, true, (138111/1000000)⟩, ⟨467, true, (44377/250000)⟩, ⟨137, true, (182421/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10425661011/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 29, 31, 32, 34, 36, 39, 40, 43, 54, 61, 66, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 128, [30, 21, 47], ⟨239, true, (324903/500000)⟩⟩, ⟨.polynomial 129, [19, 22, 28], ⟨289, true, (153807/250000)⟩⟩, ⟨.polynomial 92, [22, 52, 34], ⟨134, true, (391391/500000)⟩⟩, ⟨.polynomial 94, [19, 38, 29], ⟨135, true, (788179/1000000)⟩⟩, ⟨.polynomial 36, [54, 53, 29], ⟨137, true, (183919/500000)⟩⟩, ⟨.polynomial 37, [55, 52, 29], ⟨139, true, (423159/1000000)⟩⟩, ⟨.polynomial 38, [49, 40, 31], ⟨146, true, (226173/500000)⟩⟩, ⟨.polynomial 130, [22, 40, 48], ⟨569, true, (363269/1000000)⟩⟩]
def state104 : List Endpoint := [⟨569, true, (363269/1000000)⟩, ⟨146, true, (226173/500000)⟩, ⟨139, true, (423159/1000000)⟩, ⟨137, true, (183919/500000)⟩, ⟨135, true, (788179/1000000)⟩, ⟨134, true, (391391/500000)⟩, ⟨289, true, (153807/250000)⟩, ⟨239, true, (324903/500000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 40, [10], ⟨123, true, (269847/500000)⟩⟩, ⟨.polynomial 41, [14], ⟨13, true, (554331/1000000)⟩⟩, ⟨.polynomial 97, [7], ⟨145, false, (108609/500000)⟩⟩, ⟨.polynomial 42, [7], ⟨345, false, (211821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [52, 59, 34, 43, 41, 64, 56], ⟨456, true, (120301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [52, 56, 41, 36, 3, 50], ⟨137, false, (218337/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [52, 40, 42, 69, 27, 66, 11], ⟨347, true, (164059/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 41, 43, 70, 34, 2, 8], ⟨467, true, (180187/1000000)⟩⟩]
def state105 : List Endpoint := [⟨467, true, (180187/1000000)⟩, ⟨347, true, (164059/500000)⟩, ⟨137, false, (218337/500000)⟩, ⟨456, true, (120301/1000000)⟩, ⟨345, false, (211821/1000000)⟩, ⟨145, false, (108609/500000)⟩, ⟨13, true, (554331/1000000)⟩, ⟨123, true, (269847/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, true⟩, [53, 9, 66, 36, 6, 23], ⟨16, true, (88463/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 60, 12, 2, 7, 24], ⟨17, true, (163433/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, true⟩, [54, 44, 13, 34, 55, 63], ⟨147, false, (175133/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 44, 68, 69, 9, 29], ⟨36, true, (45969/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [6, 45, 69, 70, 11, 20], ⟨236, true, (215159/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 46, 70, 71, 58, 2], ⟨146, false, (540453/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 47, 6, 65, 66, 64, 14], ⟨579, true, (139507/1000000)⟩⟩]
def state106 : List Endpoint := [⟨579, true, (139507/1000000)⟩, ⟨146, false, (540453/1000000)⟩, ⟨236, true, (215159/1000000)⟩, ⟨36, true, (45969/200000)⟩, ⟨147, false, (175133/1000000)⟩, ⟨17, true, (163433/500000)⟩, ⟨16, true, (88463/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((91149/200000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-644027/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-173959/250000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-709007/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-554331/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-225857/500000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-647819/1000000),[])]
def factor7 : Polynomial := [((-66621/100000),[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])]
def factor8 : Polynomial := [(1,[5]), (-1,[0]), ((-127743/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-459337/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-554331/1000000),[])]
def factor11 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-132739/1000000),[])]
def factor12 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-269847/500000),[])]
def factor13 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-324903/500000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-153807/250000),[])]
def factor15 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-94639/500000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [((-788179/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor18 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-391391/500000),[])]
def factor19 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-788179/1000000),[])]
def factor20 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-423159/1000000),[])]
def factor21 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor22 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-391391/500000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-215159/1000000),[])]
def factor25 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-363269/1000000),[])]
def factor26 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-88463/250000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-15027/62500),[])]
def factor29 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-58821/125000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-139507/1000000),[])]
def factor31 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-163433/500000),[])]
def factor32 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-183919/500000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-21909/62500),[])]
def factor36 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-45969/200000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[5]),(-1,[3])]
def factor43 : Polynomial := [(1,[2]),(-1,[4])]
def factor44 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor49 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor52 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-65993/500000),[])]
def factor53 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor54 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor55 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨25, false, (91149/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((91149/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (644027/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((644027/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (173959/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((173959/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (709007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((709007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (554331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((554331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (225857/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((225857/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (647819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((647819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, false, (33379/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((33379/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (127743/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((127743/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (459337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((459337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (554331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((554331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (132739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((132739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (269847/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((269847/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (324903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((324903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (153807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((153807/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (94639/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((94639/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (211821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((211821/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (391391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((391391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (788179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((788179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (423159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((423159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (108609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((108609/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (215159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((215159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (363269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((363269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (88463/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((88463/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (15027/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((15027/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (58821/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((58821/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (139507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((139507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (163433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((163433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (183919/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((183919/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (21909/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((21909/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (45969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((45969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (65993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((65993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125667/1000000),(159911/1000000)), ((13001/100000),(220237/1000000)), ((850321/1000000),(869989/1000000)), ((196309/250000),(104783/125000)), ((850321/1000000),(870043/1000000)), ((196309/250000),(398329/500000)), ((115483/200000),(23599/40000)), ((5124/15625),(354373/1000000)), ((127001/250000),(32143/62500)), ((742899/1000000),(374351/500000)), ((983271/1000000),1), ((12807/100000),(219663/1000000)), ((300949/1000000),(77277/250000)), ((248159/250000),1)]

def box0 : Box := [((31/251),(244053/1000000)), ((31/251),(109971/250000)), ((148279/200000),(220/251)), ((677307/1000000),(220/251)), ((568309/1000000),(220/251)), ((755947/1000000),(220/251)), ((135051/500000),(5567/8000)), ((153193/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((367621/500000),1), ((31/251),(424781/1000000)), ((31/251),(95831/200000)), ((864901/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(109971/250000)⟩, ⟨1,3,true,(677307/1000000)⟩, ⟨2,2,true,(571409/1000000)⟩, ⟨3,2,true,(148279/200000)⟩, ⟨3,13,true,(864901/1000000)⟩, ⟨4,0,false,(244053/1000000)⟩, ⟨4,5,true,(755947/1000000)⟩, ⟨5,11,false,(424781/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(11889/50000)), ((31/251),(109971/250000)), ((148279/200000),(220/251)), ((145139/200000),(220/251)), ((29447/40000),(220/251)), ((38111/50000),(220/251)), ((135051/500000),(5567/8000)), ((153193/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((369551/500000),1), ((31/251),(424781/1000000)), ((176283/1000000),(352433/1000000)), ((864901/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(369551/500000)⟩, ⟨7,3,true,(145139/200000)⟩, ⟨7,4,true,(41719/62500)⟩, ⟨8,0,false,(11889/50000)⟩, ⟨8,5,true,(38111/50000)⟩, ⟨9,12,false,(352433/1000000)⟩, ⟨10,4,true,(29447/40000)⟩, ⟨11,12,true,(176283/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(11889/50000)), ((31/251),(226689/1000000)), ((773311/1000000),(220/251)), ((755311/1000000),(220/251)), ((188699/250000),(220/251)), ((38111/50000),(220/251)), ((135051/500000),(5567/8000)), ((153193/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((455679/500000),1), ((31/251),(424781/1000000)), ((177607/1000000),(352433/1000000)), ((864901/1000000),1)]
def cutGroup2 : List Cut := [⟨12,1,false,(260753/1000000)⟩, ⟨13,1,false,(226689/1000000)⟩, ⟨13,2,true,(773311/1000000)⟩, ⟨14,10,true,(186313/250000)⟩, ⟨15,12,true,(177607/1000000)⟩, ⟨16,10,true,(455679/500000)⟩, ⟨17,4,true,(188699/250000)⟩, ⟨18,3,true,(755311/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(11889/50000)), ((31/251),(226689/1000000)), ((773311/1000000),(220/251)), ((378447/500000),(856401/1000000)), ((190157/250000),(220/251)), ((38111/50000),(421817/500000)), ((135051/500000),(5567/8000)), ((153193/1000000),(545551/1000000)), ((264791/1000000),(110777/200000)), ((132271/250000),(156699/200000)), ((455679/500000),1), ((31/251),(424781/1000000)), ((281737/1000000),(352433/1000000)), ((188951/200000),1)]
def cutGroup3 : List Cut := [⟨19,4,true,(190157/250000)⟩, ⟨20,5,false,(865043/1000000)⟩, ⟨20,12,true,(281737/1000000)⟩, ⟨20,13,true,(938521/1000000)⟩, ⟨21,3,false,(856401/1000000)⟩, ⟨22,3,true,(378447/500000)⟩, ⟨23,5,false,(421817/500000)⟩, ⟨23,13,true,(188951/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(11889/50000)), ((31/251),(226689/1000000)), ((773311/1000000),(220/251)), ((378447/500000),(856401/1000000)), ((790331/1000000),(220/251)), ((38111/50000),(421817/500000)), ((125111/250000),(325939/500000)), ((14287/50000),(77843/200000)), ((264791/1000000),(110777/200000)), ((312467/500000),(765439/1000000)), ((455679/500000),1), ((31/251),(424781/1000000)), ((281737/1000000),(352433/1000000)), ((188951/200000),1)]
def cutGroup4 : List Cut := [⟨24,7,true,(14287/50000)⟩, ⟨25,4,true,(790331/1000000)⟩, ⟨25,7,false,(77843/200000)⟩, ⟨26,6,true,(491373/1000000)⟩, ⟨27,6,true,(125111/250000)⟩, ⟨28,6,false,(325939/500000)⟩, ⟨29,9,true,(312467/500000)⟩, ⟨30,9,false,(765439/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(225203/1000000)), ((31/251),(226689/1000000)), ((773311/1000000),(220/251)), ((378447/500000),(856401/1000000)), ((790331/1000000),(220/251)), ((38111/50000),(421817/500000)), ((259631/500000),(126913/200000)), ((14287/50000),(77843/200000)), ((241183/500000),(110777/200000)), ((138389/200000),(378853/500000)), ((455679/500000),1), ((31/251),(424781/1000000)), ((281737/1000000),(352433/1000000)), ((188951/200000),1)]
def cutGroup5 : List Cut := [⟨31,8,true,(453899/1000000)⟩, ⟨32,8,true,(239443/500000)⟩, ⟨32,9,true,(138389/200000)⟩, ⟨33,6,false,(126913/200000)⟩, ⟨34,8,true,(241183/500000)⟩, ⟨35,6,true,(259631/500000)⟩, ⟨36,9,false,(378853/500000)⟩, ⟨37,0,false,(225203/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(225203/1000000)), ((31/251),(226689/1000000)), ((773311/1000000),(220/251)), ((378447/500000),(421817/500000)), ((813293/1000000),(220/251)), ((38111/50000),(421817/500000)), ((8196/15625),(633749/1000000)), ((296437/1000000),(77843/200000)), ((241183/500000),(16503/31250)), ((88997/125000),(378853/500000)), ((455679/500000),1), ((31/251),(424781/1000000)), ((281737/1000000),(344823/1000000)), ((188951/200000),1)]
def cutGroup6 : List Cut := [⟨37,4,true,(813293/1000000)⟩, ⟨37,8,false,(16503/31250)⟩, ⟨37,9,true,(88997/125000)⟩, ⟨38,6,true,(8196/15625)⟩, ⟨39,6,false,(633749/1000000)⟩, ⟨40,7,true,(296437/1000000)⟩, ⟨41,12,false,(344823/1000000)⟩, ⟨42,3,false,(421817/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12543/100000),(225203/1000000)), ((32353/250000),(226689/1000000)), ((813293/1000000),(870857/1000000)), ((378447/500000),(421069/500000)), ((813293/1000000),(870857/1000000)), ((38111/50000),(421069/500000)), ((8196/15625),(633749/1000000)), ((296437/1000000),(77843/200000)), ((241183/500000),(16503/31250)), ((88997/125000),(378853/500000)), ((455679/500000),1), ((31/251),(43191/125000)), ((281737/1000000),(344823/1000000)), ((188951/200000),1)]
def cutGroup7 : List Cut := [⟨43,2,true,(813293/1000000)⟩, ⟨44,2,false,(870857/1000000)⟩, ⟨44,11,false,(43191/125000)⟩, ⟨45,4,false,(870857/1000000)⟩, ⟨46,3,false,(421069/500000)⟩, ⟨47,5,false,(421069/500000)⟩, ⟨48,1,true,(32353/250000)⟩, ⟨49,0,true,(12543/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12543/100000),(203423/1000000)), ((129759/1000000),(221051/1000000)), ((813293/1000000),(87023/100000)), ((378447/500000),(421069/500000)), ((813293/1000000),(870857/1000000)), ((152829/200000),(421069/500000)), ((8196/15625),(633749/1000000)), ((296437/1000000),(77843/200000)), ((241183/500000),(16503/31250)), ((88997/125000),(378853/500000)), ((951547/1000000),1), ((125489/1000000),(43191/125000)), ((281737/1000000),(344823/1000000)), ((188951/200000),1)]
def cutGroup8 : List Cut := [⟨50,1,true,(129759/1000000)⟩, ⟨4,0,false,(205603/1000000)⟩, ⟨8,0,false,(203423/1000000)⟩, ⟨8,5,true,(152829/200000)⟩, ⟨51,11,true,(125489/1000000)⟩, ⟨13,1,false,(221051/1000000)⟩, ⟨16,2,false,(87023/100000)⟩, ⟨16,10,true,(951547/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((12543/100000),(203423/1000000)), ((129759/1000000),(221051/1000000)), ((813293/1000000),(87023/100000)), ((153831/200000),(421069/500000)), ((813293/1000000),(870857/1000000)), ((152829/200000),(841213/1000000)), ((106163/200000),(633749/1000000)), ((296437/1000000),(379757/1000000)), ((241183/500000),(16503/31250)), ((88997/125000),(378853/500000)), ((951547/1000000),1), ((125489/1000000),(10751/31250)), ((285169/1000000),(344823/1000000)), ((118521/125000),1)]
def cutGroup9 : List Cut := [⟨16,11,false,(10751/31250)⟩, ⟨18,3,true,(153831/200000)⟩, ⟨20,12,true,(285169/1000000)⟩, ⟨20,13,true,(473809/500000)⟩, ⟨23,5,false,(841213/1000000)⟩, ⟨23,13,true,(118521/125000)⟩, ⟨25,7,false,(379757/1000000)⟩, ⟨27,6,true,(106163/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12543/100000),(203423/1000000)), ((129759/1000000),(221051/1000000)), ((813293/1000000),(87023/100000)), ((196309/250000),(421069/500000)), ((813293/1000000),(870857/1000000)), ((780909/1000000),(841213/1000000)), ((106163/200000),(613639/1000000)), ((296437/1000000),(46593/125000)), ((499653/1000000),(16503/31250)), ((180061/250000),(378853/500000)), ((951547/1000000),1), ((125489/1000000),(10751/31250)), ((285169/1000000),(81339/250000)), ((118521/125000),1)]
def cutGroup10 : List Cut := [⟨32,8,true,(19529/40000)⟩, ⟨32,9,true,(180061/250000)⟩, ⟨33,6,false,(613639/1000000)⟩, ⟨34,7,false,(46593/125000)⟩, ⟨34,8,true,(499653/1000000)⟩, ⟨34,12,false,(81339/250000)⟩, ⟨36,3,true,(196309/250000)⟩, ⟨36,5,true,(780909/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((12543/100000),(159911/1000000)), ((129759/1000000),(221051/1000000)), ((813293/1000000),(87023/100000)), ((196309/250000),(421069/500000)), ((850321/1000000),(870857/1000000)), ((780909/1000000),(841213/1000000)), ((546521/1000000),(613639/1000000)), ((301103/1000000),(361387/1000000)), ((499653/1000000),(32143/62500)), ((183501/250000),(374351/500000)), ((951547/1000000),1), ((125489/1000000),(10751/31250)), ((285169/1000000),(81339/250000)), ((118521/125000),1)]
def cutGroup11 : List Cut := [⟨36,9,false,(374351/500000)⟩, ⟨37,0,false,(159911/1000000)⟩, ⟨37,4,true,(850321/1000000)⟩, ⟨37,8,false,(32143/62500)⟩, ⟨37,9,true,(183501/250000)⟩, ⟨38,6,true,(546521/1000000)⟩, ⟨38,7,false,(361387/1000000)⟩, ⟨40,7,true,(301103/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((25119/200000),(159911/1000000)), ((129759/1000000),(221051/1000000)), ((850321/1000000),(87023/100000)), ((196309/250000),(841213/1000000)), ((850321/1000000),(87023/100000)), ((196309/250000),(841213/1000000)), ((546521/1000000),(613639/1000000)), ((301103/1000000),(361387/1000000)), ((499653/1000000),(32143/62500)), ((183501/250000),(374351/500000)), ((951547/1000000),1), ((25119/200000),(10751/31250)), ((285169/1000000),(77277/250000)), ((951439/1000000),1)]
def cutGroup12 : List Cut := [⟨52,13,true,(951439/1000000)⟩, ⟨41,12,false,(77277/250000)⟩, ⟨42,3,false,(841213/1000000)⟩, ⟨42,5,true,(196309/250000)⟩, ⟨43,2,true,(850321/1000000)⟩, ⟨43,4,false,(87023/100000)⟩, ⟨53,0,true,(25119/200000)⟩, ⟨54,11,true,(25119/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((125667/1000000),(159911/1000000)), ((13001/100000),(221051/1000000)), ((850321/1000000),(870043/1000000)), ((196309/250000),(26281/31250)), ((850321/1000000),(870043/1000000)), ((196309/250000),(26281/31250)), ((546521/1000000),(613639/1000000)), ((301103/1000000),(361387/1000000)), ((499653/1000000),(32143/62500)), ((183501/250000),(374351/500000)), ((951547/1000000),1), ((25119/200000),(54971/250000)), ((285169/1000000),(77277/250000)), ((951439/1000000),1)]
def cutGroup13 : List Cut := [⟨44,2,false,(870043/1000000)⟩, ⟨44,11,false,(54971/250000)⟩, ⟨45,4,false,(870043/1000000)⟩, ⟨46,3,false,(26281/31250)⟩, ⟨47,5,false,(26281/31250)⟩, ⟨48,1,true,(129997/1000000)⟩, ⟨49,0,true,(125667/1000000)⟩, ⟨50,1,true,(13001/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((125667/1000000),(159911/1000000)), ((13001/100000),(220237/1000000)), ((850321/1000000),(869989/1000000)), ((196309/250000),(26281/31250)), ((850321/1000000),(870043/1000000)), ((196309/250000),(398329/500000)), ((546521/1000000),(613639/1000000)), ((301103/1000000),(361387/1000000)), ((499653/1000000),(32143/62500)), ((183501/250000),(374351/500000)), ((983271/1000000),1), ((12567/100000),(219663/1000000)), ((300949/1000000),(77277/250000)), ((248159/250000),1)]
def cutGroup14 : List Cut := [⟨51,11,true,(12567/100000)⟩, ⟨13,1,false,(220237/1000000)⟩, ⟨16,2,false,(869989/1000000)⟩, ⟨16,10,true,(983271/1000000)⟩, ⟨16,11,false,(219663/1000000)⟩, ⟨20,5,false,(398329/500000)⟩, ⟨20,12,true,(300949/1000000)⟩, ⟨20,13,true,(248159/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨21,3,false,(104783/125000)⟩, ⟨55,11,true,(12807/100000)⟩, ⟨27,6,true,(115483/200000)⟩, ⟨27,7,true,(5124/15625)⟩, ⟨32,8,true,(127001/250000)⟩, ⟨32,9,true,(742899/1000000)⟩, ⟨33,6,false,(23599/40000)⟩, ⟨33,7,false,(354373/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  exact coordinate_false p hbox hs hstate106


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmmmm
