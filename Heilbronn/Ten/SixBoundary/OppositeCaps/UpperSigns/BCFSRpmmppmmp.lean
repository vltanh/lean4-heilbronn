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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpp

/-! The scalar contradiction of the BC/FS route Rpmmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9534639477667/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-25480120757/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((46301164351/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-11016929/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((4185221435021/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((389575201267/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-36147917717481/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10045433281403/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb21 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: tb17
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨569, false, (133787997/251000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨139, false, (10672107295711/15687500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (34511302622267/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (864898790473/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (38354529695491/251000000000000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20437254596029/62750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (133787997/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((133787997/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (13076912331/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((13076912331/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (261514767/552200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((261514767/552200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (35549081/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35549081/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (10672107295711/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((10672107295711/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10488655987/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10488655987/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (13038303009/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((13038303009/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34511302622267/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34511302622267/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (864898790473/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-864898790473/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (38354529695491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-38354529695491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (27200919/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27200919/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20437254596029/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20437254596029/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252816474597/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252816474597/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 5 6 8 9
def clause : Clause := [[(1,[568, 49]), (-1,[689, 45]), (-1,[589, 46]), (-1,[569, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (1,[56, 239]), (-1,[26, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 0 4 7 9
def clause : Clause := [[(-1,[47, 159]), (-1,[479, 15]), (1,[79, 145]), (-1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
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
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(-1,[25, 156]), (-1,[15, 256]), (1,[56, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (-1,[346, 25]), (-1,[46, 235]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (1,[246, 37]), (-1,[46, 237]), (-1,[26, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (-1,[468, 13]), (1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [[(-1,[467, 159]), (1,[679, 145]), (-1,[479, 156]), (-1,[469, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [[(-1,[247, 159]), (-1,[479, 125]), (1,[279, 145]), (-1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 8 0 2 4 6
def clause : Clause := [[(-1,[24, 678]), (1,[246, 78]), (-1,[46, 278]), (-1,[26, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 7 9 4 5 1 8
def clause : Clause := [[(1,[145, 789]), (-1,[158, 479]), (-1,[148, 579]), (-1,[458, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 46, 34], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [91, 74, 88, 82, 23], ⟨13, true, (54697/500000)⟩⟩, ⟨.polynomial 2, [84, 74, 83, 78, 20], ⟨36, true, (109519/1000000)⟩⟩, ⟨.polynomial 3, [93, 52, 1, 71, 24], ⟨123, true, (54229/500000)⟩⟩, ⟨.polynomial 4, [0, 52, 71, 53, 16], ⟨138, true, (99109/1000000)⟩⟩, ⟨.polynomial 5, [58, 47, 55, 51, 9], ⟨346, true, (46759/500000)⟩⟩, ⟨.polynomial 6, [55, 48, 53, 52, 10], ⟨356, true, (66507/500000)⟩⟩, ⟨.polynomial 7, [89, 45, 85, 58, 14], ⟨48, true, (1736/15625)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (1736/15625)⟩, ⟨356, true, (66507/500000)⟩, ⟨346, true, (46759/500000)⟩, ⟨138, true, (99109/1000000)⟩, ⟨123, true, (54229/500000)⟩, ⟨36, true, (109519/1000000)⟩, ⟨13, true, (54697/500000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 46, 59, 48, 15], ⟨148, true, (140881/1000000)⟩⟩, ⟨.polynomial 9, [90, 42, 80, 58, 24], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 10, [64, 41, 59, 47, 13], ⟨359, true, (45257/125000)⟩⟩, ⟨.polynomial 11, [64, 42, 56, 51, 17], ⟨149, true, (134803/1000000)⟩⟩, ⟨.polynomial 12, [62, 41, 54, 49, 17], ⟨469, true, (127313/1000000)⟩⟩, ⟨.polynomial 13, [81, 89, 6, 102, 73, 95, 31], ⟨236, true, (53353/500000)⟩⟩, ⟨.polynomial 14, [75, 90, 48, 103, 74, 91, 32], ⟨126, true, (36617/250000)⟩⟩, ⟨.polynomial 15, [75, 89, 44, 104, 73, 91, 33], ⟨269, true, (5607/40000)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (5607/40000)⟩, ⟨126, true, (36617/250000)⟩, ⟨236, true, (53353/500000)⟩, ⟨469, true, (127313/1000000)⟩, ⟨149, true, (134803/1000000)⟩, ⟨359, true, (45257/125000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨148, true, (140881/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 98, 58, 94, 5, 92, 32], ⟨356, true, (33013/200000)⟩⟩, ⟨.polynomial 17, [41, 95, 43, 93, 46, 9, 33], ⟨568, true, (98759/1000000)⟩⟩, ⟨.polynomial 18, [94, 76, 5, 106, 92, 78, 27], ⟨69, true, (26813/250000)⟩⟩, ⟨.polynomial 19, [65, 77, 61, 80, 64, 79, 31], ⟨169, true, (109143/1000000)⟩⟩, ⟨.polynomial 20, [59, 77, 47, 85, 55, 81, 22], ⟨127, true, (86243/500000)⟩⟩, ⟨.polynomial 21, [53, 63, 47, 67, 52, 64, 20], ⟨189, true, (120007/1000000)⟩⟩, ⟨.polynomial 22, [110, 64, 82, 101, 108, 11, 32], ⟨56, true, (161/1600)⟩⟩, ⟨.polynomial 23, [89, 65, 83, 73, 87, 12, 33], ⟨456, true, (110127/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (110127/1000000)⟩, ⟨56, true, (161/1600)⟩, ⟨189, true, (120007/1000000)⟩, ⟨127, true, (86243/500000)⟩, ⟨169, true, (109143/1000000)⟩, ⟨69, true, (26813/250000)⟩, ⟨568, true, (98759/1000000)⟩, ⟨356, true, (33013/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 59, 55, 76, 69, 63, 29], ⟨147, true, (69523/500000)⟩⟩, ⟨.polynomial 25, [98, 60, 58, 99, 96, 13, 27], ⟨17, true, (8503/62500)⟩⟩, ⟨.polynomial 26, [60, 61, 56, 14, 59, 13, 28], ⟨167, true, (5313/50000)⟩⟩, ⟨.polynomial 27, [102, 58, 62, 100, 101, 60, 30], ⟨79, true, (68701/500000)⟩⟩, ⟨.polynomial 28, [82, 8, 68, 70, 81, 57, 34], ⟨469, true, (36593/200000)⟩⟩, ⟨.polynomial 29, [78, 52, 60, 70, 74, 57, 34], ⟨178, true, (131659/1000000)⟩⟩, ⟨.polynomial 30, [96, 55, 91, 65, 95, 57, 33], ⟨279, true, (6989/40000)⟩⟩, ⟨.polynomial 31, [85, 56, 80, 66, 84, 58, 34], ⟨379, true, (102681/500000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (102681/500000)⟩, ⟨279, true, (6989/40000)⟩, ⟨178, true, (131659/1000000)⟩, ⟨469, true, (36593/200000)⟩, ⟨79, true, (68701/500000)⟩, ⟨167, true, (5313/50000)⟩, ⟨17, true, (8503/62500)⟩, ⟨147, true, (69523/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨379, true, (102681/500000)⟩, ⟨279, true, (6989/40000)⟩, ⟨178, true, (131659/1000000)⟩, ⟨469, true, (36593/200000)⟩, ⟨79, true, (68701/500000)⟩, ⟨167, true, (5313/50000)⟩, ⟨17, true, (8503/62500)⟩, ⟨147, true, (69523/500000)⟩, ⟨456, true, (110127/1000000)⟩, ⟨56, true, (161/1600)⟩, ⟨189, true, (120007/1000000)⟩, ⟨127, true, (86243/500000)⟩, ⟨169, true, (109143/1000000)⟩, ⟨69, true, (26813/250000)⟩, ⟨568, true, (98759/1000000)⟩, ⟨356, true, (33013/200000)⟩, ⟨269, true, (5607/40000)⟩, ⟨126, true, (36617/250000)⟩, ⟨236, true, (53353/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨148, true, (140881/1000000)⟩, ⟨346, true, (46759/500000)⟩, ⟨138, true, (99109/1000000)⟩, ⟨36, true, (109519/1000000)⟩, ⟨569, false, (133787997/251000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 29, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 62, 63, 65, 67, 68, 69, 70, 71, 74, 76, 78, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 99, 101, 102, 103, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 9, 8], ⟨45, true, (37969/125000)⟩⟩, ⟨.polynomial 33, [80, 14, 4], ⟨49, true, (383217/1000000)⟩⟩, ⟨.polynomial 34, [79, 8, 53], ⟨15, true, (5032/15625)⟩⟩, ⟨.polynomial 35, [80, 7, 50], ⟨59, true, (161701/500000)⟩⟩, ⟨.polynomial 36, [22, 73, 19], ⟨235, true, (364771/1000000)⟩⟩, ⟨.polynomial 37, [77, 74, 13], ⟨245, true, (296127/1000000)⟩⟩, ⟨.polynomial 38, [74, 17, 57], ⟨125, true, (179243/500000)⟩⟩, ⟨.polynomial 39, [76, 73, 21], ⟨258, true, (284759/1000000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (284759/1000000)⟩, ⟨125, true, (179243/500000)⟩, ⟨245, true, (296127/1000000)⟩, ⟨235, true, (364771/1000000)⟩, ⟨59, true, (161701/500000)⟩, ⟨15, true, (5032/15625)⟩, ⟨49, true, (383217/1000000)⟩, ⟨45, true, (37969/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 9, 55], ⟨259, true, (14429/40000)⟩⟩, ⟨.polynomial 41, [28, 9, 56], ⟨359, true, (470791/1000000)⟩⟩, ⟨.polynomial 42, [69, 67, 22], ⟨139, true, (295143/1000000)⟩⟩, ⟨.polynomial 43, [67, 18, 62], ⟨145, true, (162523/500000)⟩⟩, ⟨.polynomial 44, [63, 61, 17], ⟨156, true, (14613/50000)⟩⟩, ⟨.polynomial 45, [64, 61, 15], ⟨158, true, (317659/1000000)⟩⟩, ⟨.polynomial 46, [1, 51], ⟨56, true, (25927/250000)⟩⟩, ⟨.polynomial 47, [11, 39], ⟨69, true, (154897/1000000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (154897/1000000)⟩, ⟨56, true, (25927/250000)⟩, ⟨158, true, (317659/1000000)⟩, ⟨156, true, (14613/50000)⟩, ⟨145, true, (162523/500000)⟩, ⟨139, true, (295143/1000000)⟩, ⟨359, true, (470791/1000000)⟩, ⟨259, true, (14429/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [11, 47], ⟨234, true, (118737/1000000)⟩⟩, ⟨.polynomial 49, [14], ⟨13, true, (5032/15625)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (337477/500000)⟩⟩, ⟨.polynomial 51, [80], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 52, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 53, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [63, 79, 6, 45, 21, 86, 76], ⟨456, true, (164327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 0, 8, 102, 113, 6, 18], ⟨236, true, (66749/500000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (66749/500000)⟩, ⟨456, true, (164327/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (337477/500000)⟩, ⟨13, true, (5032/15625)⟩, ⟨234, true, (118737/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [64, 1, 9, 103, 108, 94, 16], ⟨268, true, (23769/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [62, 76, 31, 102, 68, 67], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [63, 77, 32, 103, 62, 61], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 78, 33, 104, 113, 96, 44], ⟨267, true, (50267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 79, 34, 105, 110, 92, 91], ⟨347, true, (47411/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 80, 35, 106, 11, 58], ⟨137, false, (292049/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [67, 81, 36, 107, 110, 90, 52], ⟨378, true, (4693/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,9, false⟩, [68, 82, 37, 108, 9, 10], ⟨179, false, (106957/500000)⟩⟩]
def state7 : List Endpoint := [⟨179, false, (106957/500000)⟩, ⟨378, true, (4693/50000)⟩, ⟨137, false, (292049/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨267, true, (50267/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨268, true, (23769/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [66, 47, 101, 8, 119, 14, 29], ⟨16, true, (161897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [66, 91, 5, 9, 100, 22, 78], ⟨169, true, (123791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [66, 91, 50, 10, 28, 98, 88], ⟨456, true, (172393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [67, 92, 51, 11, 106, 6, 87], ⟨467, true, (133963/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [68, 93, 52, 12, 28, 96, 82], ⟨568, true, (149659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [69, 94, 53, 13, 102, 6, 81], ⟨678, true, (29033/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [69, 3, 107, 110, 123, 116, 115], ⟨67, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 4, 108, 111, 122, 37, 35], ⟨69, true, (16317/100000)⟩⟩]
def state8 : List Endpoint := [⟨69, true, (16317/100000)⟩, ⟨67, true, (118069/1000000)⟩, ⟨678, true, (29033/250000)⟩, ⟨568, true, (149659/1000000)⟩, ⟨467, true, (133963/1000000)⟩, ⟨456, true, (172393/1000000)⟩, ⟨169, true, (123791/1000000)⟩, ⟨16, true, (161897/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨69, true, (16317/100000)⟩, ⟨67, true, (118069/1000000)⟩, ⟨678, true, (29033/250000)⟩, ⟨568, true, (149659/1000000)⟩, ⟨467, true, (133963/1000000)⟩, ⟨456, true, (172393/1000000)⟩, ⟨169, true, (123791/1000000)⟩, ⟨16, true, (161897/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨137, false, (292049/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨267, true, (50267/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨268, true, (23769/200000)⟩, ⟨236, true, (66749/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (337477/500000)⟩, ⟨13, true, (5032/15625)⟩, ⟨234, true, (118737/1000000)⟩, ⟨56, true, (25927/250000)⟩, ⟨158, true, (317659/1000000)⟩, ⟨156, true, (14613/50000)⟩, ⟨145, true, (162523/500000)⟩, ⟨139, true, (295143/1000000)⟩, ⟨359, true, (470791/1000000)⟩, ⟨259, true, (14429/40000)⟩, ⟨125, true, (179243/500000)⟩, ⟨59, true, (161701/500000)⟩, ⟨15, true, (5032/15625)⟩, ⟨49, true, (383217/1000000)⟩, ⟨379, true, (102681/500000)⟩, ⟨469, true, (36593/200000)⟩, ⟨167, true, (5313/50000)⟩, ⟨147, true, (69523/500000)⟩, ⟨189, true, (120007/1000000)⟩, ⟨356, true, (33013/200000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨148, true, (140881/1000000)⟩, ⟨346, true, (46759/500000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 43, 45, 47, 50, 55, 59, 60, 61, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 127, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 64, 70, 40, 94, 93, 91], ⟨26, true, (25581/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [19, 65, 71, 41, 33, 64, 58], ⟨679, true, (54241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [47, 25, 72, 39, 89, 21], ⟨36, true, (116849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [48, 26, 73, 40, 20, 46], ⟨456, false, (419541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 62, 36, 42, 23, 34, 87], ⟨17, true, (183757/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 39, 74, 75, 79, 15], ⟨346, true, (99213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 68, 41, 73, 99, 98, 97], ⟨27, true, (30977/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [50, 69, 42, 74, 61, 60], ⟨47, false, (306959/500000)⟩⟩]
def state9 : List Endpoint := [⟨47, false, (306959/500000)⟩, ⟨27, true, (30977/250000)⟩, ⟨346, true, (99213/1000000)⟩, ⟨17, true, (183757/1000000)⟩, ⟨456, false, (419541/1000000)⟩, ⟨36, true, (116849/1000000)⟩, ⟨679, true, (54241/500000)⟩, ⟨26, true, (25581/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,9, true⟩, [50, 66, 71, 75, 39, 37], ⟨79, true, (138761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [51, 67, 72, 76, 89, 37, 85], ⟨127, true, (108569/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [52, 68, 73, 77, 84, 82, 35], ⟨137, true, (400633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [53, 69, 74, 78, 5, 48, 79], ⟨367, true, (108371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 70, 75, 79, 76, 35, 18], ⟨167, true, (5527/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 71, 76, 80, 52, 35, 49], ⟨178, true, (162919/1000000)⟩⟩, ⟨.polynomial 54, [11, 14, 82], ⟨39, true, (373019/1000000)⟩⟩, ⟨.polynomial 55, [100, 36, 20], ⟨45, true, (369101/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (369101/1000000)⟩, ⟨39, true, (373019/1000000)⟩, ⟨178, true, (162919/1000000)⟩, ⟨167, true, (5527/40000)⟩, ⟨367, true, (108371/1000000)⟩, ⟨137, true, (400633/1000000)⟩, ⟨127, true, (108569/500000)⟩, ⟨79, true, (138761/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [101, 23, 80], ⟨14, true, (347897/1000000)⟩⟩, ⟨.polynomial 57, [102, 18, 21], ⟨47, true, (43129/125000)⟩⟩, ⟨.polynomial 58, [103, 18, 51], ⟨49, true, (87827/200000)⟩⟩, ⟨.polynomial 59, [103, 14, 81], ⟨15, true, (369757/1000000)⟩⟩, ⟨.polynomial 60, [41, 102, 23], ⟨58, true, (346367/1000000)⟩⟩, ⟨.polynomial 61, [105, 12, 79], ⟨59, true, (324761/1000000)⟩⟩, ⟨.polynomial 62, [37, 100, 59], ⟨235, true, (391563/1000000)⟩⟩, ⟨.polynomial 63, [38, 34, 11], ⟨237, true, (342403/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (342403/1000000)⟩, ⟨235, true, (391563/1000000)⟩, ⟨59, true, (324761/1000000)⟩, ⟨58, true, (346367/1000000)⟩, ⟨15, true, (369757/1000000)⟩, ⟨49, true, (87827/200000)⟩, ⟨47, true, (43129/125000)⟩, ⟨14, true, (347897/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [103, 102, 29], ⟨245, true, (358393/1000000)⟩⟩, ⟨.polynomial 65, [102, 15, 87], ⟨125, true, (201569/500000)⟩⟩, ⟨.polynomial 66, [37, 40, 28], ⟨278, true, (335511/1000000)⟩⟩, ⟨.polynomial 67, [97, 95, 33], ⟨139, true, (309791/1000000)⟩⟩, ⟨.polynomial 68, [90, 88, 15], ⟨156, true, (12967/40000)⟩⟩, ⟨.polynomial 69, [91, 88, 15], ⟨158, true, (348919/1000000)⟩⟩, ⟨.polynomial 70, [90, 88, 28], ⟨569, true, (147241/500000)⟩⟩, ⟨.polynomial 3, [125, 103, 50, 8, 87], ⟨123, true, (217507/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (217507/1000000)⟩, ⟨569, true, (147241/500000)⟩, ⟨158, true, (348919/1000000)⟩, ⟨156, true, (12967/40000)⟩, ⟨139, true, (309791/1000000)⟩, ⟨278, true, (335511/1000000)⟩, ⟨125, true, (201569/500000)⟩, ⟨245, true, (358393/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (217507/1000000)⟩, ⟨569, true, (147241/500000)⟩, ⟨158, true, (348919/1000000)⟩, ⟨156, true, (12967/40000)⟩, ⟨139, true, (309791/1000000)⟩, ⟨278, true, (335511/1000000)⟩, ⟨125, true, (201569/500000)⟩, ⟨245, true, (358393/1000000)⟩, ⟨237, true, (342403/1000000)⟩, ⟨235, true, (391563/1000000)⟩, ⟨59, true, (324761/1000000)⟩, ⟨58, true, (346367/1000000)⟩, ⟨15, true, (369757/1000000)⟩, ⟨49, true, (87827/200000)⟩, ⟨47, true, (43129/125000)⟩, ⟨14, true, (347897/1000000)⟩, ⟨45, true, (369101/1000000)⟩, ⟨39, true, (373019/1000000)⟩, ⟨367, true, (108371/1000000)⟩, ⟨137, true, (400633/1000000)⟩, ⟨47, false, (306959/500000)⟩, ⟨27, true, (30977/250000)⟩, ⟨456, false, (419541/1000000)⟩, ⟨36, true, (116849/1000000)⟩, ⟨26, true, (25581/250000)⟩, ⟨67, true, (118069/1000000)⟩, ⟨568, true, (149659/1000000)⟩, ⟨467, true, (133963/1000000)⟩, ⟨456, true, (172393/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨137, false, (292049/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨267, true, (50267/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨236, true, (66749/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (337477/500000)⟩, ⟨13, true, (5032/15625)⟩, ⟨234, true, (118737/1000000)⟩, ⟨145, true, (162523/500000)⟩, ⟨359, true, (470791/1000000)⟩, ⟨259, true, (14429/40000)⟩, ⟨379, true, (102681/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 28, 29, 31, 33, 35, 36, 37, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 56, 58, 59, 64, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [0, 73, 82, 74, 54], ⟨138, true, (56289/500000)⟩⟩, ⟨.polynomial 71, [78, 0, 76, 75, 39], ⟨358, true, (1816/15625)⟩⟩, ⟨.polynomial 72, [79, 6, 78, 44, 52], ⟨349, true, (276487/1000000)⟩⟩, ⟨.polynomial 73, [79, 21, 34, 75, 33], ⟨346, true, (110621/1000000)⟩⟩, ⟨.polynomial 74, [44, 74, 11, 79, 41], ⟨248, true, (14501/100000)⟩⟩, ⟨.polynomial 8, [81, 75, 80, 46, 42], ⟨148, true, (57633/250000)⟩⟩, ⟨.polynomial 75, [81, 75, 3, 76, 43], ⟨489, true, (21103/125000)⟩⟩, ⟨.polynomial 76, [99, 10, 19, 87, 58], ⟨56, true, (108943/1000000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (108943/1000000)⟩, ⟨489, true, (21103/125000)⟩, ⟨148, true, (57633/250000)⟩, ⟨248, true, (14501/100000)⟩, ⟨346, true, (110621/1000000)⟩, ⟨349, true, (276487/1000000)⟩, ⟨358, true, (1816/15625)⟩, ⟨138, true, (56289/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [24, 74, 92, 49, 64], ⟨457, true, (97813/1000000)⟩⟩, ⟨.polynomial 78, [93, 11, 20, 75, 65], ⟨578, true, (97973/1000000)⟩⟩, ⟨.polynomial 79, [49, 76, 22, 29, 60], ⟨17, true, (203181/1000000)⟩⟩, ⟨.polynomial 14, [17, 96, 14, 104, 91, 26, 70], ⟨126, true, (22089/125000)⟩⟩, ⟨.polynomial 15, [92, 25, 13, 105, 55, 97, 71], ⟨269, true, (176379/1000000)⟩⟩, ⟨.polynomial 16, [14, 101, 84, 29, 55, 98, 70], ⟨356, true, (38463/200000)⟩⟩, ⟨.polynomial 80, [84, 37, 12, 99, 89, 6, 51], ⟨68, true, (51973/500000)⟩⟩, ⟨.polynomial 81, [103, 95, 11, 107, 100, 24, 67], ⟨36, true, (118747/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (118747/1000000)⟩, ⟨68, true, (51973/500000)⟩, ⟨356, true, (38463/200000)⟩, ⟨269, true, (176379/1000000)⟩, ⟨126, true, (22089/125000)⟩, ⟨17, true, (203181/1000000)⟩, ⟨578, true, (97973/1000000)⟩, ⟨457, true, (97813/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [88, 59, 87, 22, 20, 96, 70], ⟨169, true, (33151/250000)⟩⟩, ⟨.polynomial 82, [9, 21, 18, 56, 27, 89, 67], ⟨69, true, (45291/250000)⟩⟩, ⟨.polynomial 83, [111, 36, 103, 26, 42, 49, 52], ⟨246, true, (47517/500000)⟩⟩, ⟨.polynomial 22, [111, 90, 99, 36, 43, 61, 72], ⟨56, true, (16437/125000)⟩⟩, ⟨.polynomial 24, [94, 87, 85, 51, 24, 11, 69], ⟨147, true, (74689/500000)⟩⟩, ⟨.polynomial 27, [35, 86, 88, 33, 34, 87, 69], ⟨79, true, (47357/250000)⟩⟩, ⟨.polynomial 84, [92, 41, 20, 1, 97, 88, 59], ⟨178, true, (103381/500000)⟩⟩, ⟨.polynomial 28, [100, 6, 64, 94, 99, 24, 73], ⟨469, true, (198813/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (198813/1000000)⟩, ⟨178, true, (103381/500000)⟩, ⟨79, true, (47357/250000)⟩, ⟨147, true, (74689/500000)⟩, ⟨56, true, (16437/125000)⟩, ⟨246, true, (47517/500000)⟩, ⟨69, true, (45291/250000)⟩, ⟨169, true, (33151/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [31, 86, 30, 91, 105, 87, 72], ⟨279, true, (25059/125000)⟩⟩, ⟨.polynomial 85, [95, 69, 23, 92, 100, 88, 62], ⟨789, true, (126001/1000000)⟩⟩, ⟨.polynomial 86, [10, 8, 97], ⟨39, true, (392911/1000000)⟩⟩, ⟨.polynomial 32, [112, 7, 55], ⟨45, true, (396889/1000000)⟩⟩, ⟨.polynomial 34, [112, 17, 94], ⟨15, true, (389181/1000000)⟩⟩, ⟨.polynomial 87, [9, 14, 55], ⟨58, true, (385101/1000000)⟩⟩, ⟨.polynomial 35, [114, 8, 93], ⟨59, true, (93857/250000)⟩⟩, ⟨.polynomial 36, [66, 111, 17], ⟨235, true, (418813/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (418813/1000000)⟩, ⟨59, true, (93857/250000)⟩, ⟨58, true, (385101/1000000)⟩, ⟨15, true, (389181/1000000)⟩, ⟨45, true, (396889/1000000)⟩, ⟨39, true, (392911/1000000)⟩, ⟨789, true, (126001/1000000)⟩, ⟨279, true, (25059/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [13, 112, 60], ⟨245, true, (360427/1000000)⟩⟩, ⟨.polynomial 88, [14, 65, 60], ⟨247, true, (329531/1000000)⟩⟩, ⟨.polynomial 40, [113, 9, 97], ⟨259, true, (48309/125000)⟩⟩, ⟨.polynomial 89, [85, 107, 38], ⟨356, false, (11483/25000)⟩⟩, ⟨.polynomial 42, [108, 107, 19], ⟨139, true, (79651/250000)⟩⟩, ⟨.polynomial 90, [67, 81, 66], ⟨139, false, (11853/20000)⟩⟩, ⟨.polynomial 43, [29, 17, 104], ⟨145, true, (340191/1000000)⟩⟩, ⟨.polynomial 91, [30, 106, 102], ⟨459, true, (283813/1000000)⟩⟩]
def state17 : List Endpoint := [⟨459, true, (283813/1000000)⟩, ⟨145, true, (340191/1000000)⟩, ⟨139, false, (11853/20000)⟩, ⟨139, true, (79651/250000)⟩, ⟨356, false, (11483/25000)⟩, ⟨259, true, (48309/125000)⟩, ⟨247, true, (329531/1000000)⟩, ⟨245, true, (360427/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨459, true, (283813/1000000)⟩, ⟨145, true, (340191/1000000)⟩, ⟨139, false, (11853/20000)⟩, ⟨139, true, (79651/250000)⟩, ⟨356, false, (11483/25000)⟩, ⟨259, true, (48309/125000)⟩, ⟨247, true, (329531/1000000)⟩, ⟨245, true, (360427/1000000)⟩, ⟨235, true, (418813/1000000)⟩, ⟨59, true, (93857/250000)⟩, ⟨58, true, (385101/1000000)⟩, ⟨15, true, (389181/1000000)⟩, ⟨45, true, (396889/1000000)⟩, ⟨39, true, (392911/1000000)⟩, ⟨789, true, (126001/1000000)⟩, ⟨469, true, (198813/1000000)⟩, ⟨178, true, (103381/500000)⟩, ⟨147, true, (74689/500000)⟩, ⟨56, true, (16437/125000)⟩, ⟨246, true, (47517/500000)⟩, ⟨69, true, (45291/250000)⟩, ⟨169, true, (33151/250000)⟩, ⟨36, true, (118747/1000000)⟩, ⟨68, true, (51973/500000)⟩, ⟨356, true, (38463/200000)⟩, ⟨269, true, (176379/1000000)⟩, ⟨126, true, (22089/125000)⟩, ⟨17, true, (203181/1000000)⟩, ⟨578, true, (97973/1000000)⟩, ⟨489, true, (21103/125000)⟩, ⟨148, true, (57633/250000)⟩, ⟨248, true, (14501/100000)⟩, ⟨358, true, (1816/15625)⟩, ⟨138, true, (56289/500000)⟩, ⟨156, true, (12967/40000)⟩, ⟨278, true, (335511/1000000)⟩, ⟨125, true, (201569/500000)⟩, ⟨47, true, (43129/125000)⟩, ⟨137, true, (400633/1000000)⟩, ⟨47, false, (306959/500000)⟩, ⟨27, true, (30977/250000)⟩, ⟨456, false, (419541/1000000)⟩, ⟨26, true, (25581/250000)⟩, ⟨67, true, (118069/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (470791/1000000)⟩, ⟨379, true, (102681/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 38, 39, 43, 45, 46, 54, 59, 60, 61, 62, 64, 65, 69, 71, 73, 74, 76, 77, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [72, 28, 16], ⟨158, true, (79547/200000)⟩⟩, ⟨.polynomial 92, [29, 70, 15], ⟨589, true, (158487/500000)⟩⟩, ⟨.polynomial 48, [10, 60], ⟨234, true, (136329/1000000)⟩⟩, ⟨.polynomial 93, [27, 44], ⟨346, true, (28361/250000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (389181/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (659809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [72, 82, 26, 28, 18, 87, 6], ⟨456, true, (88607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [73, 83, 27, 29, 44, 52, 80], ⟨467, true, (2226/15625)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (2226/15625)⟩, ⟨456, true, (88607/500000)⟩, ⟨134, false, (659809/1000000)⟩, ⟨13, true, (389181/1000000)⟩, ⟨346, true, (28361/250000)⟩, ⟨234, true, (136329/1000000)⟩, ⟨589, true, (158487/500000)⟩, ⟨158, true, (79547/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 1, 26, 97, 106, 5, 16], ⟨236, true, (145171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [74, 2, 27, 98, 71, 64], ⟨156, false, (276611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [49, 2, 53, 99, 104, 41, 45], ⟨268, true, (139739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 83, 38, 99, 53, 95, 37], ⟨267, true, (106109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [74, 84, 39, 100, 7, 69], ⟨137, false, (574639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [75, 85, 40, 101, 103, 45, 46], ⟨378, true, (25727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [76, 86, 41, 102, 26, 15], ⟨457, true, (51931/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 87, 42, 103, 25, 14], ⟨578, true, (11031/100000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (11031/100000)⟩, ⟨457, true, (51931/500000)⟩, ⟨378, true, (25727/250000)⟩, ⟨137, false, (574639/1000000)⟩, ⟨267, true, (106109/1000000)⟩, ⟨268, true, (139739/1000000)⟩, ⟨156, false, (276611/500000)⟩, ⟨236, true, (145171/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [76, 40, 100, 7, 109, 29, 25], ⟨69, true, (184491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [76, 93, 42, 8, 24, 98, 17], ⟨456, true, (183673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [77, 94, 43, 9, 24, 63, 91], ⟨467, true, (144851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [78, 95, 44, 10, 54, 5, 33], ⟨678, true, (17011/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [78, 2, 104, 39, 60, 57, 108], ⟨67, true, (135197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [79, 3, 105, 40, 107, 100, 53], ⟨368, true, (48099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 96, 99, 18, 120, 119, 117], ⟨26, true, (51269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [17, 97, 100, 19, 74, 96, 91], ⟨679, true, (108837/1000000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (108837/1000000)⟩, ⟨26, true, (51269/500000)⟩, ⟨368, true, (48099/500000)⟩, ⟨67, true, (135197/1000000)⟩, ⟨678, true, (17011/125000)⟩, ⟨467, true, (144851/1000000)⟩, ⟨456, true, (183673/1000000)⟩, ⟨69, true, (184491/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [81, 58, 101, 48, 115, 19], ⟨36, true, (17699/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [82, 97, 63, 77, 123, 121, 120], ⟨27, true, (129873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 98, 64, 78, 21, 37], ⟨17, true, (109591/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [29, 48, 103, 104, 106, 57, 56], ⟨468, true, (1581/12500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [30, 49, 104, 105, 60, 27, 26], ⟨568, true, (191901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [84, 101, 46, 14, 94, 93], ⟨47, false, (612769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [84, 99, 103, 15, 115, 66, 112], ⟨127, true, (112953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [85, 100, 104, 16, 111, 109, 34], ⟨137, true, (2593/6250)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (2593/6250)⟩, ⟨127, true, (112953/500000)⟩, ⟨47, false, (612769/1000000)⟩, ⟨568, true, (191901/1000000)⟩, ⟨468, true, (1581/12500)⟩, ⟨17, true, (109591/500000)⟩, ⟨27, true, (129873/1000000)⟩, ⟨36, true, (17699/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨137, true, (2593/6250)⟩, ⟨127, true, (112953/500000)⟩, ⟨47, false, (612769/1000000)⟩, ⟨568, true, (191901/1000000)⟩, ⟨468, true, (1581/12500)⟩, ⟨17, true, (109591/500000)⟩, ⟨27, true, (129873/1000000)⟩, ⟨36, true, (17699/125000)⟩, ⟨679, true, (108837/1000000)⟩, ⟨26, true, (51269/500000)⟩, ⟨368, true, (48099/500000)⟩, ⟨67, true, (135197/1000000)⟩, ⟨678, true, (17011/125000)⟩, ⟨467, true, (144851/1000000)⟩, ⟨456, true, (183673/1000000)⟩, ⟨69, true, (184491/1000000)⟩, ⟨578, true, (11031/100000)⟩, ⟨457, true, (51931/500000)⟩, ⟨137, false, (574639/1000000)⟩, ⟨267, true, (106109/1000000)⟩, ⟨268, true, (139739/1000000)⟩, ⟨156, false, (276611/500000)⟩, ⟨236, true, (145171/1000000)⟩, ⟨134, false, (659809/1000000)⟩, ⟨13, true, (389181/1000000)⟩, ⟨346, true, (28361/250000)⟩, ⟨234, true, (136329/1000000)⟩, ⟨139, true, (79651/250000)⟩, ⟨356, false, (11483/25000)⟩, ⟨259, true, (48309/125000)⟩, ⟨59, true, (93857/250000)⟩, ⟨789, true, (126001/1000000)⟩, ⟨469, true, (198813/1000000)⟩, ⟨178, true, (103381/500000)⟩, ⟨147, true, (74689/500000)⟩, ⟨56, true, (16437/125000)⟩, ⟨246, true, (47517/500000)⟩, ⟨169, true, (33151/250000)⟩, ⟨68, true, (51973/500000)⟩, ⟨356, true, (38463/200000)⟩, ⟨358, true, (1816/15625)⟩, ⟨156, true, (12967/40000)⟩, ⟨179, false, (106957/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (470791/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 28, 29, 35, 36, 37, 41, 46, 47, 48, 49, 50, 51, 53, 55, 56, 64, 66, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [51, 66, 70, 17, 25, 39, 73], ⟨367, true, (116517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [52, 67, 71, 18, 72, 42, 38], ⟨167, true, (73541/500000)⟩⟩, ⟨.polynomial 94, [9, 13, 1], ⟨37, true, (196653/500000)⟩⟩, ⟨.polynomial 54, [10, 18, 76], ⟨39, true, (419083/1000000)⟩⟩, ⟨.polynomial 55, [90, 39, 18], ⟨45, true, (408169/1000000)⟩⟩, ⟨.polynomial 57, [91, 16, 18], ⟨47, true, (46631/125000)⟩⟩, ⟨.polynomial 58, [92, 21, 38], ⟨49, true, (29769/62500)⟩⟩, ⟨.polynomial 59, [92, 12, 76], ⟨15, true, (202591/500000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (202591/500000)⟩, ⟨49, true, (29769/62500)⟩, ⟨47, true, (46631/125000)⟩, ⟨45, true, (408169/1000000)⟩, ⟨39, true, (419083/1000000)⟩, ⟨37, true, (196653/500000)⟩, ⟨167, true, (73541/500000)⟩, ⟨367, true, (116517/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [43, 46, 11], ⟨58, true, (427343/1000000)⟩⟩, ⟨.polynomial 62, [31, 90, 48], ⟨235, true, (215243/500000)⟩⟩, ⟨.polynomial 63, [32, 29, 9], ⟨237, true, (367797/1000000)⟩⟩, ⟨.polynomial 64, [47, 92, 25], ⟨245, true, (371707/1000000)⟩⟩, ⟨.polynomial 65, [92, 13, 81], ⟨125, true, (205953/500000)⟩⟩, ⟨.polynomial 66, [32, 33, 25], ⟨278, true, (23871/62500)⟩⟩, ⟨.polynomial 95, [31, 48, 83], ⟨145, true, (1082/3125)⟩⟩, ⟨.polynomial 96, [32, 85, 81], ⟨459, true, (144931/500000)⟩⟩]
def state23 : List Endpoint := [⟨459, true, (144931/500000)⟩, ⟨145, true, (1082/3125)⟩, ⟨278, true, (23871/62500)⟩, ⟨125, true, (205953/500000)⟩, ⟨245, true, (371707/1000000)⟩, ⟨237, true, (367797/1000000)⟩, ⟨235, true, (215243/500000)⟩, ⟨58, true, (427343/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [85, 83, 14], ⟨156, true, (166541/500000)⟩⟩, ⟨.polynomial 69, [86, 33, 50], ⟨158, true, (51259/125000)⟩⟩, ⟨.polynomial 70, [85, 84, 26], ⟨569, true, (294837/1000000)⟩⟩, ⟨.polynomial 97, [35, 85, 50], ⟨589, true, (329311/1000000)⟩⟩, ⟨.polynomial 3, [114, 95, 44, 10, 84], ⟨123, true, (264781/1000000)⟩⟩, ⟨.polynomial 98, [45, 20, 18, 95, 39], ⟨36, true, (28513/200000)⟩⟩, ⟨.polynomial 4, [1, 62, 105, 97, 79], ⟨138, true, (126583/1000000)⟩⟩, ⟨.polynomial 71, [101, 0, 99, 98, 46], ⟨358, true, (121513/1000000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (121513/1000000)⟩, ⟨138, true, (126583/1000000)⟩, ⟨36, true, (28513/200000)⟩, ⟨123, true, (264781/1000000)⟩, ⟨589, true, (329311/1000000)⟩, ⟨569, true, (294837/1000000)⟩, ⟨158, true, (51259/125000)⟩, ⟨156, true, (166541/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [102, 51, 101, 72, 78], ⟨349, true, (277729/1000000)⟩⟩, ⟨.polynomial 73, [102, 24, 68, 99, 43], ⟨346, true, (118587/1000000)⟩⟩, ⟨.polynomial 7, [115, 98, 21, 102, 73], ⟨48, true, (210027/1000000)⟩⟩, ⟨.polynomial 74, [53, 99, 15, 103, 74], ⟨248, true, (154403/1000000)⟩⟩, ⟨.polynomial 8, [105, 100, 104, 13, 75], ⟨148, true, (236973/1000000)⟩⟩, ⟨.polynomial 75, [105, 13, 4, 101, 76], ⟨489, true, (172503/1000000)⟩⟩, ⟨.polynomial 77, [25, 99, 115, 15, 89], ⟨457, true, (1661/15625)⟩⟩, ⟨.polynomial 78, [116, 13, 22, 100, 90], ⟨578, true, (118001/1000000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (118001/1000000)⟩, ⟨457, true, (1661/15625)⟩, ⟨489, true, (172503/1000000)⟩, ⟨148, true, (236973/1000000)⟩, ⟨248, true, (154403/1000000)⟩, ⟨48, true, (210027/1000000)⟩, ⟨346, true, (118587/1000000)⟩, ⟨349, true, (277729/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 99, [107, 104, 8, 17, 82], ⟨345, true, (12841/100000)⟩⟩, ⟨.polynomial 79, [57, 102, 25, 33, 87], ⟨17, true, (116541/500000)⟩⟩, ⟨.polynomial 15, [115, 27, 15, 127, 63, 120, 96], ⟨269, true, (184941/1000000)⟩⟩, ⟨.polynomial 16, [16, 124, 108, 30, 83, 121, 95], ⟨356, true, (49191/250000)⟩⟩, ⟨.polynomial 19, [110, 65, 109, 23, 63, 117, 93], ⟨169, true, (34489/250000)⟩⟩, ⟨.polynomial 100, [112, 46, 29, 59, 61, 118, 101], ⟨126, true, (189591/1000000)⟩⟩, ⟨.polynomial 101, [124, 15, 42, 62, 11, 112, 61], ⟨68, true, (122047/1000000)⟩⟩, ⟨.polynomial 82, [74, 66, 20, 63, 69, 113, 93], ⟨69, true, (109273/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (109273/500000)⟩, ⟨68, true, (122047/1000000)⟩, ⟨126, true, (189591/1000000)⟩, ⟨169, true, (34489/250000)⟩, ⟨356, true, (49191/250000)⟩, ⟨269, true, (184941/1000000)⟩, ⟨17, true, (116541/500000)⟩, ⟨345, true, (12841/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨69, true, (109273/500000)⟩, ⟨68, true, (122047/1000000)⟩, ⟨126, true, (189591/1000000)⟩, ⟨169, true, (34489/250000)⟩, ⟨356, true, (49191/250000)⟩, ⟨269, true, (184941/1000000)⟩, ⟨17, true, (116541/500000)⟩, ⟨345, true, (12841/100000)⟩, ⟨578, true, (118001/1000000)⟩, ⟨457, true, (1661/15625)⟩, ⟨489, true, (172503/1000000)⟩, ⟨148, true, (236973/1000000)⟩, ⟨248, true, (154403/1000000)⟩, ⟨346, true, (118587/1000000)⟩, ⟨358, true, (121513/1000000)⟩, ⟨138, true, (126583/1000000)⟩, ⟨36, true, (28513/200000)⟩, ⟨589, true, (329311/1000000)⟩, ⟨569, true, (294837/1000000)⟩, ⟨158, true, (51259/125000)⟩, ⟨156, true, (166541/500000)⟩, ⟨145, true, (1082/3125)⟩, ⟨278, true, (23871/62500)⟩, ⟨125, true, (205953/500000)⟩, ⟨245, true, (371707/1000000)⟩, ⟨237, true, (367797/1000000)⟩, ⟨15, true, (202591/500000)⟩, ⟨49, true, (29769/62500)⟩, ⟨47, true, (46631/125000)⟩, ⟨39, true, (419083/1000000)⟩, ⟨167, true, (73541/500000)⟩, ⟨367, true, (116517/1000000)⟩, ⟨137, true, (2593/6250)⟩, ⟨47, false, (612769/1000000)⟩, ⟨568, true, (191901/1000000)⟩, ⟨27, true, (129873/1000000)⟩, ⟨26, true, (51269/500000)⟩, ⟨368, true, (48099/500000)⟩, ⟨67, true, (135197/1000000)⟩, ⟨467, true, (144851/1000000)⟩, ⟨456, true, (183673/1000000)⟩, ⟨137, false, (574639/1000000)⟩, ⟨156, false, (276611/500000)⟩, ⟨236, true, (145171/1000000)⟩, ⟨139, true, (79651/250000)⟩, ⟨356, false, (11483/25000)⟩, ⟨469, true, (198813/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨347, true, (47411/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (470791/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38, 39, 40, 42, 43, 46, 49, 50, 51, 53, 54, 58, 61, 62, 67, 68, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [19, 78, 17, 79, 73, 37, 45], ⟨189, true, (84591/500000)⟩⟩, ⟨.polynomial 83, [98, 32, 91, 26, 37, 49, 51], ⟨246, true, (100171/1000000)⟩⟩, ⟨.polynomial 22, [98, 80, 87, 31, 38, 55, 63], ⟨56, true, (137319/1000000)⟩⟩, ⟨.polynomial 24, [83, 78, 76, 51, 47, 12, 61], ⟨147, true, (38529/250000)⟩⟩, ⟨.polynomial 27, [32, 77, 79, 30, 31, 78, 61], ⟨79, true, (25743/125000)⟩⟩, ⟨.polynomial 102, [44, 78, 80, 25, 51, 79, 62], ⟨679, true, (55547/500000)⟩⟩, ⟨.polynomial 84, [83, 38, 20, 2, 87, 80, 58], ⟨178, true, (43111/200000)⟩⟩, ⟨.polynomial 28, [14, 10, 28, 85, 89, 25, 66], ⟨469, true, (202763/1000000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (202763/1000000)⟩, ⟨178, true, (43111/200000)⟩, ⟨679, true, (55547/500000)⟩, ⟨79, true, (25743/125000)⟩, ⟨147, true, (38529/250000)⟩, ⟨56, true, (137319/1000000)⟩, ⟨246, true, (100171/1000000)⟩, ⟨189, true, (84591/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [32, 78, 31, 83, 94, 79, 65], ⟨279, true, (204097/1000000)⟩⟩, ⟨.polynomial 31, [16, 79, 89, 84, 91, 80, 66], ⟨379, true, (206167/1000000)⟩⟩, ⟨.polynomial 85, [87, 0, 24, 85, 91, 81, 62], ⟨789, true, (127853/1000000)⟩⟩, ⟨.polynomial 32, [101, 8, 51], ⟨45, true, (51749/125000)⟩⟩, ⟨.polynomial 33, [102, 12, 4], ⟨49, true, (514309/1000000)⟩⟩, ⟨.polynomial 34, [102, 19, 87], ⟨15, true, (209541/500000)⟩⟩, ⟨.polynomial 87, [11, 15, 48], ⟨58, true, (451267/1000000)⟩⟩, ⟨.polynomial 35, [104, 10, 86], ⟨59, true, (48993/125000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (48993/125000)⟩, ⟨58, true, (451267/1000000)⟩, ⟨15, true, (209541/500000)⟩, ⟨49, true, (514309/1000000)⟩, ⟨45, true, (51749/125000)⟩, ⟨789, true, (127853/1000000)⟩, ⟨379, true, (206167/1000000)⟩, ⟨279, true, (204097/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [59, 101, 20], ⟨235, true, (86987/200000)⟩⟩, ⟨.polynomial 37, [15, 102, 57], ⟨245, true, (94211/250000)⟩⟩, ⟨.polynomial 103, [16, 23, 10], ⟨249, true, (3903/8000)⟩⟩, ⟨.polynomial 40, [103, 10, 90], ⟨259, true, (390097/1000000)⟩⟩, ⟨.polynomial 41, [74, 10, 91], ⟨359, true, (117899/250000)⟩⟩, ⟨.polynomial 42, [100, 99, 24], ⟨139, true, (80989/250000)⟩⟩, ⟨.polynomial 90, [63, 12, 69], ⟨139, false, (291193/500000)⟩⟩, ⟨.polynomial 43, [32, 19, 97], ⟨145, true, (17671/50000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (17671/50000)⟩, ⟨139, false, (291193/500000)⟩, ⟨139, true, (80989/250000)⟩, ⟨359, true, (117899/250000)⟩, ⟨259, true, (390097/1000000)⟩, ⟨249, true, (3903/8000)⟩, ⟨245, true, (94211/250000)⟩, ⟨235, true, (86987/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [33, 99, 95], ⟨459, true, (18269/62500)⟩⟩, ⟨.polynomial 45, [99, 33, 18], ⟨158, true, (106639/250000)⟩⟩, ⟨.polynomial 104, [98, 97, 20], ⟨569, true, (148547/500000)⟩⟩, ⟨.polynomial 92, [35, 98, 16], ⟨589, true, (169427/500000)⟩⟩, ⟨.polynomial 105, [14, 70], ⟨16, true, (192449/1000000)⟩⟩, ⟨.polynomial 48, [12, 89], ⟨234, true, (141577/1000000)⟩⟩, ⟨.polynomial 49, [16], ⟨13, true, (209541/500000)⟩⟩, ⟨.polynomial 50, [7], ⟨134, false, (32329/50000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (32329/50000)⟩, ⟨13, true, (209541/500000)⟩, ⟨234, true, (141577/1000000)⟩, ⟨16, true, (192449/1000000)⟩, ⟨589, true, (169427/500000)⟩, ⟨569, true, (148547/500000)⟩, ⟨158, true, (106639/250000)⟩, ⟨459, true, (18269/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [39], ⟨135, false, (87159/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [101, 111, 33, 49, 21, 40, 8], ⟨456, true, (94359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [102, 112, 34, 50, 62, 82, 109], ⟨467, true, (18747/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [102, 1, 32, 125, 133, 5, 18], ⟨236, true, (74377/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [102, 112, 7, 126, 127, 117, 51], ⟨368, true, (97147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [70, 2, 75, 127, 131, 49, 59], ⟨268, true, (150399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [102, 112, 44, 127, 74, 123, 40], ⟨267, true, (53977/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [103, 113, 45, 128, 132, 46, 121], ⟨347, true, (38633/200000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (38633/200000)⟩, ⟨267, true, (53977/500000)⟩, ⟨268, true, (150399/1000000)⟩, ⟨368, true, (97147/1000000)⟩, ⟨236, true, (74377/500000)⟩, ⟨467, true, (18747/125000)⟩, ⟨456, true, (94359/500000)⟩, ⟨135, false, (87159/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨347, true, (38633/200000)⟩, ⟨267, true, (53977/500000)⟩, ⟨268, true, (150399/1000000)⟩, ⟨368, true, (97147/1000000)⟩, ⟨236, true, (74377/500000)⟩, ⟨467, true, (18747/125000)⟩, ⟨135, false, (87159/100000)⟩, ⟨134, false, (32329/50000)⟩, ⟨13, true, (209541/500000)⟩, ⟨234, true, (141577/1000000)⟩, ⟨589, true, (169427/500000)⟩, ⟨569, true, (148547/500000)⟩, ⟨158, true, (106639/250000)⟩, ⟨459, true, (18269/62500)⟩, ⟨145, true, (17671/50000)⟩, ⟨139, false, (291193/500000)⟩, ⟨139, true, (80989/250000)⟩, ⟨359, true, (117899/250000)⟩, ⟨259, true, (390097/1000000)⟩, ⟨249, true, (3903/8000)⟩, ⟨245, true, (94211/250000)⟩, ⟨59, true, (48993/125000)⟩, ⟨58, true, (451267/1000000)⟩, ⟨15, true, (209541/500000)⟩, ⟨49, true, (514309/1000000)⟩, ⟨45, true, (51749/125000)⟩, ⟨789, true, (127853/1000000)⟩, ⟨469, true, (202763/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨56, true, (137319/1000000)⟩, ⟨246, true, (100171/1000000)⟩, ⟨189, true, (84591/500000)⟩, ⟨69, true, (109273/500000)⟩, ⟨68, true, (122047/1000000)⟩, ⟨169, true, (34489/250000)⟩, ⟨356, true, (49191/250000)⟩, ⟨269, true, (184941/1000000)⟩, ⟨17, true, (116541/500000)⟩, ⟨345, true, (12841/100000)⟩, ⟨489, true, (172503/1000000)⟩, ⟨148, true, (236973/1000000)⟩, ⟨346, true, (118587/1000000)⟩, ⟨358, true, (121513/1000000)⟩, ⟨138, true, (126583/1000000)⟩, ⟨156, true, (166541/500000)⟩, ⟨278, true, (23871/62500)⟩, ⟨125, true, (205953/500000)⟩, ⟨47, true, (46631/125000)⟩, ⟨167, true, (73541/500000)⟩, ⟨367, true, (116517/1000000)⟩, ⟨137, true, (2593/6250)⟩, ⟨27, true, (129873/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 50, 51, 53, 54, 55, 60, 62, 63, 68, 70, 71, 72, 75, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 76, 37, 91, 8, 6], ⟨137, false, (566903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [67, 77, 38, 92, 94, 43, 44], ⟨378, true, (107801/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [68, 78, 39, 93, 27, 16], ⟨457, true, (108137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 79, 40, 94, 25, 15], ⟨578, true, (24739/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [67, 84, 40, 8, 24, 42, 17], ⟨456, true, (191471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [68, 85, 41, 9, 50, 3, 31], ⟨678, true, (7281/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [68, 1, 93, 36, 57, 53, 97], ⟨67, true, (140977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 85, 88, 48, 107, 106, 104], ⟨26, true, (102733/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (102733/1000000)⟩, ⟨67, true, (140977/1000000)⟩, ⟨678, true, (7281/50000)⟩, ⟨456, true, (191471/1000000)⟩, ⟨578, true, (24739/200000)⟩, ⟨457, true, (108137/1000000)⟩, ⟨378, true, (107801/1000000)⟩, ⟨137, false, (566903/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 52, 89, 43, 102, 16], ⟨36, true, (1209/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [15, 53, 90, 44, 15], ⟨356, false, (111377/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 86, 60, 67, 110, 108, 107], ⟨27, true, (131399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [17, 87, 61, 68, 19, 34], ⟨17, true, (244201/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 60, 61, 93, 96, 12], ⟨346, true, (60391/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [28, 47, 93, 94, 96, 53, 52], ⟨468, true, (64343/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [29, 48, 94, 95, 56, 26, 24], ⟨568, true, (204931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [75, 91, 43, 12, 84, 83], ⟨47, false, (306121/500000)⟩⟩]
def state33 : List Endpoint := [⟨47, false, (306121/500000)⟩, ⟨568, true, (204931/1000000)⟩, ⟨468, true, (64343/500000)⟩, ⟨346, true, (60391/500000)⟩, ⟨17, true, (244201/1000000)⟩, ⟨27, true, (131399/1000000)⟩, ⟨356, false, (111377/250000)⟩, ⟨36, true, (1209/8000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [75, 89, 93, 13, 104, 62, 101], ⟨127, true, (56907/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [76, 90, 94, 14, 101, 99, 33], ⟨137, true, (41813/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [77, 91, 95, 15, 5, 53, 98], ⟨367, true, (7427/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [78, 92, 96, 16, 97, 63, 53], ⟨167, true, (15041/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [79, 93, 97, 17, 60, 32, 51], ⟨178, true, (46607/200000)⟩⟩, ⟨.polynomial 94, [12, 14, 2], ⟨37, true, (205467/500000)⟩⟩, ⟨.polynomial 54, [13, 54, 102], ⟨39, true, (462671/1000000)⟩⟩, ⟨.polynomial 55, [115, 52, 18], ⟨45, true, (42179/100000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (42179/100000)⟩, ⟨39, true, (462671/1000000)⟩, ⟨37, true, (205467/500000)⟩, ⟨178, true, (46607/200000)⟩, ⟨167, true, (15041/100000)⟩, ⟨367, true, (7427/62500)⟩, ⟨137, true, (41813/100000)⟩, ⟨127, true, (56907/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (42179/100000)⟩, ⟨39, true, (462671/1000000)⟩, ⟨37, true, (205467/500000)⟩, ⟨178, true, (46607/200000)⟩, ⟨167, true, (15041/100000)⟩, ⟨367, true, (7427/62500)⟩, ⟨137, true, (41813/100000)⟩, ⟨127, true, (56907/250000)⟩, ⟨47, false, (306121/500000)⟩, ⟨568, true, (204931/1000000)⟩, ⟨468, true, (64343/500000)⟩, ⟨17, true, (244201/1000000)⟩, ⟨27, true, (131399/1000000)⟩, ⟨356, false, (111377/250000)⟩, ⟨26, true, (102733/1000000)⟩, ⟨67, true, (140977/1000000)⟩, ⟨678, true, (7281/50000)⟩, ⟨456, true, (191471/1000000)⟩, ⟨578, true, (24739/200000)⟩, ⟨457, true, (108137/1000000)⟩, ⟨137, false, (566903/1000000)⟩, ⟨347, true, (38633/200000)⟩, ⟨267, true, (53977/500000)⟩, ⟨268, true, (150399/1000000)⟩, ⟨368, true, (97147/1000000)⟩, ⟨236, true, (74377/500000)⟩, ⟨467, true, (18747/125000)⟩, ⟨135, false, (87159/100000)⟩, ⟨134, false, (32329/50000)⟩, ⟨13, true, (209541/500000)⟩, ⟨234, true, (141577/1000000)⟩, ⟨569, true, (148547/500000)⟩, ⟨139, true, (80989/250000)⟩, ⟨359, true, (117899/250000)⟩, ⟨259, true, (390097/1000000)⟩, ⟨249, true, (3903/8000)⟩, ⟨59, true, (48993/125000)⟩, ⟨49, true, (514309/1000000)⟩, ⟨789, true, (127853/1000000)⟩, ⟨469, true, (202763/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨56, true, (137319/1000000)⟩, ⟨246, true, (100171/1000000)⟩, ⟨68, true, (122047/1000000)⟩, ⟨345, true, (12841/100000)⟩, ⟨358, true, (121513/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 40, 41, 42, 43, 45, 48, 50, 51, 52, 53, 54, 57, 62, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [84, 15, 26], ⟨47, true, (383953/1000000)⟩⟩, ⟨.polynomial 59, [84, 12, 71], ⟨15, true, (430201/1000000)⟩⟩, ⟨.polynomial 60, [43, 45, 11], ⟨58, true, (464297/1000000)⟩⟩, ⟨.polynomial 63, [28, 25, 8], ⟨237, true, (18777/50000)⟩⟩, ⟨.polynomial 64, [46, 84, 21], ⟨245, true, (192321/500000)⟩⟩, ⟨.polynomial 106, [47, 27, 31], ⟨247, true, (358101/1000000)⟩⟩, ⟨.polynomial 65, [85, 13, 76], ⟨125, true, (103407/250000)⟩⟩, ⟨.polynomial 66, [29, 30, 23], ⟨278, true, (403973/1000000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (403973/1000000)⟩, ⟨125, true, (103407/250000)⟩, ⟨247, true, (358101/1000000)⟩, ⟨245, true, (192321/500000)⟩, ⟨237, true, (18777/50000)⟩, ⟨58, true, (464297/1000000)⟩, ⟨15, true, (430201/1000000)⟩, ⟨47, true, (383953/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 95, [27, 48, 78], ⟨145, true, (355253/1000000)⟩⟩, ⟨.polynomial 68, [79, 77, 13], ⟨156, true, (33641/100000)⟩⟩, ⟨.polynomial 69, [80, 28, 13], ⟨158, true, (44973/100000)⟩⟩, ⟨.polynomial 97, [29, 78, 49], ⟨589, true, (86137/250000)⟩⟩, ⟨.polynomial 107, [41, 57, 97, 88, 77], ⟨138, true, (16467/125000)⟩⟩, ⟨.polynomial 98, [42, 18, 15, 88, 33], ⟨36, true, (155259/1000000)⟩⟩, ⟨.polynomial 71, [58, 1, 91, 90, 42], ⟨358, true, (125983/1000000)⟩⟩, ⟨.polynomial 73, [93, 20, 36, 90, 35], ⟨346, true, (122553/1000000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (122553/1000000)⟩, ⟨358, true, (125983/1000000)⟩, ⟨36, true, (155259/1000000)⟩, ⟨138, true, (16467/125000)⟩, ⟨589, true, (86137/250000)⟩, ⟨158, true, (44973/100000)⟩, ⟨156, true, (33641/100000)⟩, ⟨145, true, (355253/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 7, [102, 89, 16, 93, 66], ⟨48, true, (214167/1000000)⟩⟩, ⟨.polynomial 74, [47, 90, 12, 94, 67], ⟨248, true, (159929/1000000)⟩⟩, ⟨.polynomial 8, [96, 91, 95, 9, 68], ⟨148, true, (239713/1000000)⟩⟩, ⟨.polynomial 77, [19, 89, 102, 10, 79], ⟨457, true, (54747/500000)⟩⟩, ⟨.polynomial 78, [103, 9, 17, 90, 80], ⟨578, true, (32199/250000)⟩⟩, ⟨.polynomial 99, [97, 94, 6, 12, 73], ⟨345, true, (131641/1000000)⟩⟩, ⟨.polynomial 79, [51, 92, 20, 28, 49], ⟨17, true, (125549/500000)⟩⟩, ⟨.polynomial 15, [103, 60, 54, 113, 57, 107, 86], ⟨269, true, (95539/500000)⟩⟩]
def state37 : List Endpoint := [⟨269, true, (95539/500000)⟩, ⟨17, true, (125549/500000)⟩, ⟨345, true, (131641/1000000)⟩, ⟨578, true, (32199/250000)⟩, ⟨457, true, (54747/500000)⟩, ⟨148, true, (239713/1000000)⟩, ⟨248, true, (159929/1000000)⟩, ⟨48, true, (214167/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 16, [55, 110, 98, 24, 57, 108, 85], ⟨356, true, (199123/1000000)⟩⟩, ⟨.polynomial 19, [100, 59, 99, 18, 57, 105, 83], ⟨169, true, (139277/1000000)⟩⟩, ⟨.polynomial 100, [102, 40, 24, 51, 55, 106, 91], ⟨126, true, (198821/1000000)⟩⟩, ⟨.polynomial 101, [111, 14, 37, 56, 10, 102, 55], ⟨68, true, (3329/25000)⟩⟩, ⟨.polynomial 82, [69, 60, 59, 57, 64, 103, 55], ⟨69, true, (23571/100000)⟩⟩, ⟨.polynomial 21, [18, 103, 17, 104, 98, 53, 42], ⟨189, true, (37217/200000)⟩⟩, ⟨.polynomial 83, [120, 35, 114, 26, 44, 51, 78], ⟨246, true, (51117/500000)⟩⟩, ⟨.polynomial 22, [120, 105, 111, 32, 45, 64, 88], ⟨56, true, (71467/500000)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (71467/500000)⟩, ⟨246, true, (51117/500000)⟩, ⟨189, true, (37217/200000)⟩, ⟨69, true, (23571/100000)⟩, ⟨68, true, (3329/25000)⟩, ⟨126, true, (198821/1000000)⟩, ⟨169, true, (139277/1000000)⟩, ⟨356, true, (199123/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [108, 103, 101, 53, 64, 12, 87], ⟨147, true, (156679/1000000)⟩⟩, ⟨.polynomial 27, [32, 102, 104, 31, 70, 103, 87], ⟨79, true, (1363/6250)⟩⟩, ⟨.polynomial 108, [28, 103, 105, 27, 69, 104, 88], ⟨279, true, (206777/1000000)⟩⟩, ⟨.polynomial 102, [61, 104, 106, 25, 74, 105, 89], ⟨679, true, (11313/100000)⟩⟩, ⟨.polynomial 28, [14, 10, 27, 110, 114, 67, 63], ⟨469, true, (206699/1000000)⟩⟩, ⟨.polynomial 31, [15, 103, 113, 108, 115, 104, 91], ⟨379, true, (206697/1000000)⟩⟩, ⟨.polynomial 85, [111, 0, 23, 109, 115, 105, 88], ⟨789, true, (129373/1000000)⟩⟩, ⟨.polynomial 109, [68, 88, 71], ⟨39, true, (247019/500000)⟩⟩]
def state39 : List Endpoint := [⟨39, true, (247019/500000)⟩, ⟨789, true, (129373/1000000)⟩, ⟨379, true, (206697/1000000)⟩, ⟨469, true, (206699/1000000)⟩, ⟨679, true, (11313/100000)⟩, ⟨279, true, (206777/1000000)⟩, ⟨79, true, (1363/6250)⟩, ⟨147, true, (156679/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨39, true, (247019/500000)⟩, ⟨789, true, (129373/1000000)⟩, ⟨379, true, (206697/1000000)⟩, ⟨469, true, (206699/1000000)⟩, ⟨679, true, (11313/100000)⟩, ⟨279, true, (206777/1000000)⟩, ⟨79, true, (1363/6250)⟩, ⟨147, true, (156679/1000000)⟩, ⟨56, true, (71467/500000)⟩, ⟨246, true, (51117/500000)⟩, ⟨189, true, (37217/200000)⟩, ⟨69, true, (23571/100000)⟩, ⟨68, true, (3329/25000)⟩, ⟨126, true, (198821/1000000)⟩, ⟨169, true, (139277/1000000)⟩, ⟨356, true, (199123/1000000)⟩, ⟨269, true, (95539/500000)⟩, ⟨17, true, (125549/500000)⟩, ⟨345, true, (131641/1000000)⟩, ⟨578, true, (32199/250000)⟩, ⟨457, true, (54747/500000)⟩, ⟨148, true, (239713/1000000)⟩, ⟨248, true, (159929/1000000)⟩, ⟨48, true, (214167/1000000)⟩, ⟨346, true, (122553/1000000)⟩, ⟨358, true, (125983/1000000)⟩, ⟨36, true, (155259/1000000)⟩, ⟨138, true, (16467/125000)⟩, ⟨156, true, (33641/100000)⟩, ⟨278, true, (403973/1000000)⟩, ⟨47, true, (383953/1000000)⟩, ⟨178, true, (46607/200000)⟩, ⟨167, true, (15041/100000)⟩, ⟨367, true, (7427/62500)⟩, ⟨137, true, (41813/100000)⟩, ⟨47, false, (306121/500000)⟩, ⟨568, true, (204931/1000000)⟩, ⟨27, true, (131399/1000000)⟩, ⟨26, true, (102733/1000000)⟩, ⟨67, true, (140977/1000000)⟩, ⟨456, true, (191471/1000000)⟩, ⟨137, false, (566903/1000000)⟩, ⟨347, true, (38633/200000)⟩, ⟨236, true, (74377/500000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 39, 43, 44, 45, 46, 48, 49, 52, 54, 55, 57, 60, 61, 65, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 110, [26, 39, 33], ⟨37, true, (103767/250000)⟩⟩, ⟨.polynomial 32, [82, 9, 41], ⟨45, true, (85481/200000)⟩⟩, ⟨.polynomial 33, [83, 13, 5], ⟨49, true, (535409/1000000)⟩⟩, ⟨.polynomial 34, [83, 20, 70], ⟨15, true, (218549/500000)⟩⟩, ⟨.polynomial 87, [12, 16, 40], ⟨58, true, (19241/40000)⟩⟩, ⟨.polynomial 35, [85, 11, 69], ⟨59, true, (5051/12500)⟩⟩, ⟨.polynomial 36, [49, 83, 21], ⟨235, true, (440877/1000000)⟩⟩, ⟨.polynomial 37, [16, 84, 47], ⟨245, true, (77341/200000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (77341/200000)⟩, ⟨235, true, (440877/1000000)⟩, ⟨59, true, (5051/12500)⟩, ⟨58, true, (19241/40000)⟩, ⟨15, true, (218549/500000)⟩, ⟨49, true, (535409/1000000)⟩, ⟨45, true, (85481/200000)⟩, ⟨37, true, (103767/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [84, 13, 72], ⟨259, true, (392777/1000000)⟩⟩, ⟨.polynomial 41, [57, 11, 73], ⟨359, true, (236063/500000)⟩⟩, ⟨.polynomial 42, [82, 81, 24], ⟨139, true, (325277/1000000)⟩⟩, ⟨.polynomial 90, [52, 13, 55], ⟨139, false, (14353/25000)⟩⟩, ⟨.polynomial 43, [32, 19, 79], ⟨145, true, (359173/1000000)⟩⟩, ⟨.polynomial 91, [33, 81, 77], ⟨459, true, (147747/500000)⟩⟩, ⟨.polynomial 45, [81, 33, 45], ⟨158, true, (454831/1000000)⟩⟩, ⟨.polynomial 104, [80, 79, 19], ⟨569, true, (29913/100000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (29913/100000)⟩, ⟨158, true, (454831/1000000)⟩, ⟨459, true, (147747/500000)⟩, ⟨145, true, (359173/1000000)⟩, ⟨139, false, (14353/25000)⟩, ⟨139, true, (325277/1000000)⟩, ⟨359, true, (236063/500000)⟩, ⟨259, true, (392777/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 92, [35, 80, 17], ⟨589, true, (351169/1000000)⟩⟩, ⟨.polynomial 48, [10, 70], ⟨234, true, (143511/1000000)⟩⟩, ⟨.polynomial 49, [14], ⟨13, true, (218549/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (640827/1000000)⟩⟩, ⟨.polynomial 51, [38], ⟨135, false, (868359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [82, 92, 32, 47, 19, 39, 7], ⟨456, true, (195599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [83, 93, 33, 48, 52, 64, 90], ⟨467, true, (154207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [83, 1, 31, 104, 111, 5, 16], ⟨236, true, (150351/1000000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (150351/1000000)⟩, ⟨467, true, (154207/1000000)⟩, ⟨456, true, (195599/1000000)⟩, ⟨135, false, (868359/1000000)⟩, ⟨134, false, (640827/1000000)⟩, ⟨13, true, (218549/500000)⟩, ⟨234, true, (143511/1000000)⟩, ⟨589, true, (351169/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [59, 1, 63, 105, 108, 46, 53], ⟨268, true, (2432/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 92, 42, 105, 63, 102, 38], ⟨267, true, (54641/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 93, 43, 106, 109, 44, 101], ⟨347, true, (97743/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [84, 94, 44, 107, 8, 6], ⟨137, false, (140511/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [85, 95, 45, 108, 110, 53, 55], ⟨378, true, (55503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [86, 96, 46, 109, 27, 16], ⟨457, true, (110837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [87, 97, 47, 110, 53, 100, 51], ⟨478, true, (130747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [88, 98, 48, 111, 26, 16], ⟨578, true, (4121/31250)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (4121/31250)⟩, ⟨478, true, (130747/1000000)⟩, ⟨457, true, (110837/1000000)⟩, ⟨378, true, (55503/500000)⟩, ⟨137, false, (140511/250000)⟩, ⟨347, true, (97743/500000)⟩, ⟨267, true, (54641/500000)⟩, ⟨268, true, (2432/15625)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [86, 103, 48, 8, 24, 50, 18], ⟨456, true, (9793/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [87, 104, 49, 9, 62, 4, 34], ⟨678, true, (150857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [87, 1, 111, 43, 71, 64, 114], ⟨67, true, (28623/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [88, 2, 112, 44, 113, 109, 60], ⟨368, true, (48943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 105, 108, 60, 124, 123, 121], ⟨26, true, (5141/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [16, 65, 109, 52, 16], ⟨356, false, (438949/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 105, 72, 86, 126, 124, 123], ⟨27, true, (131843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [18, 106, 73, 87, 122, 99, 98], ⟨47, false, (305859/500000)⟩⟩]
def state44 : List Endpoint := [⟨47, false, (305859/500000)⟩, ⟨27, true, (131843/1000000)⟩, ⟨356, false, (438949/1000000)⟩, ⟨26, true, (5141/50000)⟩, ⟨368, true, (48943/500000)⟩, ⟨67, true, (28623/200000)⟩, ⟨678, true, (150857/1000000)⟩, ⟨456, true, (9793/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨47, false, (305859/500000)⟩, ⟨27, true, (131843/1000000)⟩, ⟨356, false, (438949/1000000)⟩, ⟨26, true, (5141/50000)⟩, ⟨368, true, (48943/500000)⟩, ⟨67, true, (28623/200000)⟩, ⟨678, true, (150857/1000000)⟩, ⟨456, true, (9793/50000)⟩, ⟨578, true, (4121/31250)⟩, ⟨478, true, (130747/1000000)⟩, ⟨457, true, (110837/1000000)⟩, ⟨137, false, (140511/250000)⟩, ⟨347, true, (97743/500000)⟩, ⟨267, true, (54641/500000)⟩, ⟨268, true, (2432/15625)⟩, ⟨236, true, (150351/1000000)⟩, ⟨467, true, (154207/1000000)⟩, ⟨135, false, (868359/1000000)⟩, ⟨134, false, (640827/1000000)⟩, ⟨13, true, (218549/500000)⟩, ⟨234, true, (143511/1000000)⟩, ⟨589, true, (351169/1000000)⟩, ⟨569, true, (29913/100000)⟩, ⟨158, true, (454831/1000000)⟩, ⟨139, false, (14353/25000)⟩, ⟨139, true, (325277/1000000)⟩, ⟨359, true, (236063/500000)⟩, ⟨259, true, (392777/1000000)⟩, ⟨59, true, (5051/12500)⟩, ⟨15, true, (218549/500000)⟩, ⟨49, true, (535409/1000000)⟩, ⟨37, true, (103767/250000)⟩, ⟨39, true, (247019/500000)⟩, ⟨789, true, (129373/1000000)⟩, ⟨469, true, (206699/1000000)⟩, ⟨147, true, (156679/1000000)⟩, ⟨56, true, (71467/500000)⟩, ⟨246, true, (51117/500000)⟩, ⟨189, true, (37217/200000)⟩, ⟨68, true, (3329/25000)⟩, ⟨169, true, (139277/1000000)⟩, ⟨356, true, (199123/1000000)⟩, ⟨345, true, (131641/1000000)⟩, ⟨148, true, (239713/1000000)⟩, ⟨358, true, (125983/1000000)⟩, ⟨156, true, (33641/100000)⟩, ⟨167, true, (15041/100000)⟩, ⟨367, true, (7427/62500)⟩, ⟨137, true, (41813/100000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 34, 36, 37, 39, 40, 41, 43, 47, 48, 49, 50, 52, 54, 55, 58, 61, 65, 68, 72, 73, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [17, 71, 48, 53, 19, 29], ⟨17, true, (128641/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 47, 48, 77, 20, 32], ⟨36, true, (32219/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 48, 49, 78, 81, 14], ⟨346, true, (30999/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 49, 50, 79, 81, 46, 12], ⟨468, true, (26053/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [28, 44, 79, 80, 48, 27, 25], ⟨568, true, (215729/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [60, 73, 77, 15, 84, 82, 30], ⟨137, true, (104733/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [61, 74, 78, 16, 3, 47, 81], ⟨367, true, (59963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [62, 75, 79, 17, 80, 52, 47], ⟨167, true, (151629/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (151629/1000000)⟩, ⟨367, true, (59963/500000)⟩, ⟨137, true, (104733/250000)⟩, ⟨568, true, (215729/1000000)⟩, ⟨468, true, (26053/200000)⟩, ⟨346, true, (30999/250000)⟩, ⟨36, true, (32219/200000)⟩, ⟨17, true, (128641/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [63, 76, 80, 18, 51, 31, 46], ⟨178, true, (24939/100000)⟩⟩, ⟨.polynomial 94, [7, 14, 2], ⟨37, true, (53017/125000)⟩⟩, ⟨.polynomial 55, [94, 46, 17], ⟨45, true, (215897/500000)⟩⟩, ⟨.polynomial 57, [95, 16, 27], ⟨47, true, (195161/500000)⟩⟩, ⟨.polynomial 59, [95, 11, 83], ⟨15, true, (221641/500000)⟩⟩, ⟨.polynomial 60, [49, 52, 8], ⟨58, true, (491823/1000000)⟩⟩, ⟨.polynomial 64, [51, 94, 21], ⟨245, true, (195547/500000)⟩⟩, ⟨.polynomial 66, [28, 29, 21], ⟨278, true, (415787/1000000)⟩⟩]
def state46 : List Endpoint := [⟨278, true, (415787/1000000)⟩, ⟨245, true, (195547/500000)⟩, ⟨58, true, (491823/1000000)⟩, ⟨15, true, (221641/500000)⟩, ⟨47, true, (195161/500000)⟩, ⟨45, true, (215897/500000)⟩, ⟨37, true, (53017/125000)⟩, ⟨178, true, (24939/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 95, [26, 51, 87], ⟨145, true, (90129/250000)⟩⟩, ⟨.polynomial 68, [88, 86, 9], ⟨156, true, (337629/1000000)⟩⟩, ⟨.polynomial 69, [89, 26, 9], ⟨158, true, (237131/500000)⟩⟩, ⟨.polynomial 97, [27, 87, 52], ⟨589, true, (70849/200000)⟩⟩, ⟨.polynomial 107, [39, 64, 105, 97, 86], ⟨138, true, (68231/500000)⟩⟩, ⟨.polynomial 98, [40, 14, 11, 97, 32], ⟨36, true, (81723/500000)⟩⟩, ⟨.polynomial 71, [64, 1, 100, 99, 40], ⟨358, true, (128749/1000000)⟩⟩, ⟨.polynomial 73, [102, 16, 35, 99, 34], ⟨346, true, (3121/25000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (3121/25000)⟩, ⟨358, true, (128749/1000000)⟩, ⟨36, true, (81723/500000)⟩, ⟨138, true, (68231/500000)⟩, ⟨589, true, (70849/200000)⟩, ⟨158, true, (237131/500000)⟩, ⟨156, true, (337629/1000000)⟩, ⟨145, true, (90129/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [110, 98, 13, 102, 76], ⟨48, true, (27151/125000)⟩⟩, ⟨.polynomial 74, [45, 99, 10, 103, 77], ⟨248, true, (162477/1000000)⟩⟩, ⟨.polynomial 8, [105, 100, 104, 9, 78], ⟨148, true, (7541/31250)⟩⟩, ⟨.polynomial 77, [16, 98, 110, 10, 89], ⟨457, true, (22329/200000)⟩⟩, ⟨.polynomial 78, [111, 9, 14, 99, 90], ⟨578, true, (34033/250000)⟩⟩, ⟨.polynomial 99, [106, 103, 6, 12, 83], ⟨345, true, (133641/1000000)⟩⟩, ⟨.polynomial 79, [49, 101, 17, 24, 47], ⟨17, true, (260669/1000000)⟩⟩, ⟨.polynomial 15, [111, 61, 53, 121, 58, 115, 95], ⟨269, true, (194757/1000000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (194757/1000000)⟩, ⟨17, true, (260669/1000000)⟩, ⟨345, true, (133641/1000000)⟩, ⟨578, true, (34033/250000)⟩, ⟨457, true, (22329/200000)⟩, ⟨148, true, (7541/31250)⟩, ⟨248, true, (162477/1000000)⟩, ⟨48, true, (27151/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [54, 118, 107, 21, 58, 116, 95], ⟨356, true, (12561/62500)⟩⟩, ⟨.polynomial 111, [109, 61, 108, 20, 58, 69, 99], ⟨169, true, (142953/1000000)⟩⟩, ⟨.polynomial 100, [111, 37, 21, 49, 53, 114, 100], ⟨126, true, (203829/1000000)⟩⟩, ⟨.polynomial 101, [119, 14, 31, 54, 10, 111, 53], ⟨68, true, (70089/500000)⟩⟩, ⟨.polynomial 82, [72, 61, 58, 55, 64, 112, 53], ⟨69, true, (61847/250000)⟩⟩, ⟨.polynomial 21, [18, 112, 17, 113, 107, 41, 39], ⟨189, true, (98137/500000)⟩⟩, ⟨.polynomial 22, [127, 113, 118, 70, 41, 64, 97], ⟨56, true, (29387/200000)⟩⟩, ⟨.polynomial 24, [116, 111, 109, 51, 64, 11, 96], ⟨147, true, (158087/1000000)⟩⟩]
def state49 : List Endpoint := [⟨147, true, (158087/1000000)⟩, ⟨56, true, (29387/200000)⟩, ⟨189, true, (98137/500000)⟩, ⟨69, true, (61847/250000)⟩, ⟨68, true, (70089/500000)⟩, ⟨126, true, (203829/1000000)⟩, ⟨169, true, (142953/1000000)⟩, ⟨356, true, (12561/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨147, true, (158087/1000000)⟩, ⟨56, true, (29387/200000)⟩, ⟨189, true, (98137/500000)⟩, ⟨69, true, (61847/250000)⟩, ⟨68, true, (70089/500000)⟩, ⟨126, true, (203829/1000000)⟩, ⟨169, true, (142953/1000000)⟩, ⟨356, true, (12561/62500)⟩, ⟨269, true, (194757/1000000)⟩, ⟨17, true, (260669/1000000)⟩, ⟨345, true, (133641/1000000)⟩, ⟨578, true, (34033/250000)⟩, ⟨457, true, (22329/200000)⟩, ⟨148, true, (7541/31250)⟩, ⟨248, true, (162477/1000000)⟩, ⟨48, true, (27151/125000)⟩, ⟨346, true, (3121/25000)⟩, ⟨358, true, (128749/1000000)⟩, ⟨36, true, (81723/500000)⟩, ⟨138, true, (68231/500000)⟩, ⟨158, true, (237131/500000)⟩, ⟨156, true, (337629/1000000)⟩, ⟨145, true, (90129/250000)⟩, ⟨278, true, (415787/1000000)⟩, ⟨15, true, (221641/500000)⟩, ⟨47, true, (195161/500000)⟩, ⟨178, true, (24939/100000)⟩, ⟨167, true, (151629/1000000)⟩, ⟨367, true, (59963/500000)⟩, ⟨137, true, (104733/250000)⟩, ⟨568, true, (215729/1000000)⟩, ⟨47, false, (305859/500000)⟩, ⟨27, true, (131843/1000000)⟩, ⟨26, true, (5141/50000)⟩, ⟨67, true, (28623/200000)⟩, ⟨678, true, (150857/1000000)⟩, ⟨456, true, (9793/50000)⟩, ⟨478, true, (130747/1000000)⟩, ⟨137, false, (140511/250000)⟩, ⟨347, true, (97743/500000)⟩, ⟨236, true, (150351/1000000)⟩, ⟨467, true, (154207/1000000)⟩, ⟨135, false, (868359/1000000)⟩, ⟨13, true, (218549/500000)⟩, ⟨569, true, (29913/100000)⟩, ⟨139, true, (325277/1000000)⟩, ⟨49, true, (535409/1000000)⟩, ⟨469, true, (206699/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 40, 41, 43, 45, 46, 47, 49, 51, 52, 55, 56, 57, 59, 62, 65, 70, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [25, 69, 71, 24, 46, 70, 55], ⟨79, true, (224737/1000000)⟩⟩, ⟨.polynomial 102, [42, 70, 72, 22, 48, 71, 56], ⟨679, true, (114671/1000000)⟩⟩, ⟨.polynomial 28, [12, 8, 24, 76, 80, 46, 44], ⟨469, true, (41987/200000)⟩⟩, ⟨.polynomial 112, [92, 38, 86, 26, 36, 40, 52], ⟨246, true, (20759/200000)⟩⟩, ⟨.polynomial 31, [14, 70, 80, 75, 82, 71, 59], ⟨379, true, (103513/500000)⟩⟩, ⟨.polynomial 113, [25, 76, 18, 72, 78, 71, 60], ⟨789, true, (26547/200000)⟩⟩, ⟨.polynomial 109, [49, 56, 51], ⟨39, true, (4107/8000)⟩⟩, ⟨.polynomial 110, [25, 41, 35], ⟨37, true, (426487/1000000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (426487/1000000)⟩, ⟨39, true, (4107/8000)⟩, ⟨789, true, (26547/200000)⟩, ⟨379, true, (103513/500000)⟩, ⟨246, true, (20759/200000)⟩, ⟨469, true, (41987/200000)⟩, ⟨679, true, (114671/1000000)⟩, ⟨79, true, (224737/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 32, [91, 9, 44], ⟨45, true, (87159/200000)⟩⟩, ⟨.polynomial 33, [92, 12, 6], ⟨49, true, (550323/1000000)⟩⟩, ⟨.polynomial 34, [92, 19, 80], ⟨15, true, (446669/1000000)⟩⟩, ⟨.polynomial 87, [12, 15, 41], ⟨58, true, (251421/500000)⟩⟩, ⟨.polynomial 35, [94, 11, 79], ⟨59, true, (410737/1000000)⟩⟩, ⟨.polynomial 36, [53, 92, 20], ⟨235, true, (444327/1000000)⟩⟩, ⟨.polynomial 41, [66, 9, 81], ⟨359, true, (94491/200000)⟩⟩, ⟨.polynomial 42, [90, 89, 21], ⟨139, true, (328953/1000000)⟩⟩]
def state51 : List Endpoint := [⟨139, true, (328953/1000000)⟩, ⟨359, true, (94491/200000)⟩, ⟨235, true, (444327/1000000)⟩, ⟨59, true, (410737/1000000)⟩, ⟨58, true, (251421/500000)⟩, ⟨15, true, (446669/1000000)⟩, ⟨49, true, (550323/1000000)⟩, ⟨45, true, (87159/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 90, [54, 11, 64], ⟨139, false, (142233/250000)⟩⟩, ⟨.polynomial 43, [29, 17, 87], ⟨145, true, (90683/250000)⟩⟩, ⟨.polynomial 91, [30, 89, 85], ⟨459, true, (59529/200000)⟩⟩, ⟨.polynomial 45, [89, 30, 45], ⟨158, true, (239261/500000)⟩⟩, ⟨.polynomial 104, [88, 87, 18], ⟨569, true, (300671/1000000)⟩⟩, ⟨.polynomial 92, [32, 88, 15], ⟨589, true, (361867/1000000)⟩⟩, ⟨.polynomial 48, [8, 79], ⟨234, true, (72317/500000)⟩⟩, ⟨.polynomial 49, [12], ⟨13, true, (446669/1000000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (446669/1000000)⟩, ⟨234, true, (72317/500000)⟩, ⟨589, true, (361867/1000000)⟩, ⟨569, true, (300671/1000000)⟩, ⟨158, true, (239261/500000)⟩, ⟨459, true, (59529/200000)⟩, ⟨145, true, (90683/250000)⟩, ⟨139, false, (142233/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [6], ⟨134, false, (159317/250000)⟩⟩, ⟨.polynomial 51, [35], ⟨135, false, (866359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [90, 100, 29, 44, 17, 36, 7], ⟨456, true, (199967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [91, 101, 30, 45, 52, 66, 98], ⟨467, true, (157029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [91, 1, 29, 111, 118, 5, 14], ⟨236, true, (37837/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [60, 1, 63, 112, 115, 43, 52], ⟨268, true, (19791/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 100, 39, 112, 63, 109, 35], ⟨267, true, (11/100)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [92, 101, 40, 113, 116, 41, 109], ⟨347, true, (98461/500000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (98461/500000)⟩, ⟨267, true, (11/100)⟩, ⟨268, true, (19791/125000)⟩, ⟨236, true, (37837/250000)⟩, ⟨467, true, (157029/1000000)⟩, ⟨456, true, (199967/1000000)⟩, ⟨135, false, (866359/1000000)⟩, ⟨134, false, (159317/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, true, (98461/500000)⟩, ⟨267, true, (11/100)⟩, ⟨268, true, (19791/125000)⟩, ⟨236, true, (37837/250000)⟩, ⟨467, true, (157029/1000000)⟩, ⟨456, true, (199967/1000000)⟩, ⟨135, false, (866359/1000000)⟩, ⟨134, false, (159317/250000)⟩, ⟨13, true, (446669/1000000)⟩, ⟨589, true, (361867/1000000)⟩, ⟨569, true, (300671/1000000)⟩, ⟨158, true, (239261/500000)⟩, ⟨145, true, (90683/250000)⟩, ⟨139, false, (142233/250000)⟩, ⟨139, true, (328953/1000000)⟩, ⟨359, true, (94491/200000)⟩, ⟨59, true, (410737/1000000)⟩, ⟨58, true, (251421/500000)⟩, ⟨15, true, (446669/1000000)⟩, ⟨49, true, (550323/1000000)⟩, ⟨45, true, (87159/200000)⟩, ⟨37, true, (426487/1000000)⟩, ⟨39, true, (4107/8000)⟩, ⟨789, true, (26547/200000)⟩, ⟨246, true, (20759/200000)⟩, ⟨469, true, (41987/200000)⟩, ⟨147, true, (158087/1000000)⟩, ⟨56, true, (29387/200000)⟩, ⟨189, true, (98137/500000)⟩, ⟨68, true, (70089/500000)⟩, ⟨169, true, (142953/1000000)⟩, ⟨356, true, (12561/62500)⟩, ⟨269, true, (194757/1000000)⟩, ⟨17, true, (260669/1000000)⟩, ⟨345, true, (133641/1000000)⟩, ⟨148, true, (7541/31250)⟩, ⟨48, true, (27151/125000)⟩, ⟨346, true, (3121/25000)⟩, ⟨358, true, (128749/1000000)⟩, ⟨138, true, (68231/500000)⟩, ⟨156, true, (337629/1000000)⟩, ⟨278, true, (415787/1000000)⟩, ⟨167, true, (151629/1000000)⟩, ⟨367, true, (59963/500000)⟩, ⟨137, true, (104733/250000)⟩, ⟨27, true, (131843/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 36, 38, 39, 40, 41, 42, 45, 47, 48, 49, 51, 53, 55, 59, 60, 61, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [59, 68, 33, 80, 8, 6], ⟨137, false, (559259/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [60, 69, 34, 81, 83, 39, 40], ⟨378, true, (113243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [61, 70, 35, 82, 22, 14], ⟨457, true, (112521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 71, 36, 83, 39, 74, 38], ⟨478, true, (131401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [63, 72, 37, 84, 21, 15], ⟨578, true, (27657/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 36, 82, 8, 50, 26, 85], ⟨67, true, (28911/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [62, 78, 38, 9, 47, 4, 29], ⟨678, true, (154527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [62, 12, 84, 31, 85, 82, 45], ⟨368, true, (98377/1000000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (98377/1000000)⟩, ⟨678, true, (154527/1000000)⟩, ⟨67, true, (28911/200000)⟩, ⟨578, true, (27657/200000)⟩, ⟨478, true, (131401/1000000)⟩, ⟨457, true, (112521/1000000)⟩, ⟨378, true, (113243/1000000)⟩, ⟨137, false, (559259/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 78, 81, 45, 95, 94, 92], ⟨26, true, (823/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [15, 49, 82, 40, 15], ⟨356, false, (43573/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 78, 54, 60, 97, 95, 94], ⟨27, true, (16501/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [17, 79, 55, 61, 19, 29], ⟨17, true, (4124/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [11, 54, 55, 85, 20, 33], ⟨36, true, (166703/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 55, 56, 86, 89, 13], ⟨346, true, (1257/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 56, 57, 87, 89, 49, 10], ⟨468, true, (131189/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [28, 45, 87, 88, 53, 26, 24], ⟨568, true, (22403/100000)⟩⟩]
def state55 : List Endpoint := [⟨568, true, (22403/100000)⟩, ⟨468, true, (131189/1000000)⟩, ⟨346, true, (1257/10000)⟩, ⟨36, true, (166703/1000000)⟩, ⟨17, true, (4124/15625)⟩, ⟨27, true, (16501/125000)⟩, ⟨356, false, (43573/100000)⟩, ⟨26, true, (823/8000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [68, 81, 85, 13, 92, 90, 30], ⟨137, true, (84233/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [69, 82, 86, 14, 3, 48, 89], ⟨367, true, (193/1600)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [70, 83, 87, 15, 88, 58, 48], ⟨167, true, (152907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [71, 84, 88, 16, 54, 30, 47], ⟨178, true, (4071/15625)⟩⟩, ⟨.polynomial 94, [7, 14, 2], ⟨37, true, (431883/1000000)⟩⟩, ⟨.polynomial 55, [102, 48, 26], ⟨45, true, (219951/500000)⟩⟩, ⟨.polynomial 57, [103, 16, 26], ⟨47, true, (49323/125000)⟩⟩, ⟨.polynomial 59, [103, 11, 91], ⟨15, true, (28121/62500)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (28121/62500)⟩, ⟨47, true, (49323/125000)⟩, ⟨45, true, (219951/500000)⟩, ⟨37, true, (431883/1000000)⟩, ⟨178, true, (4071/15625)⟩, ⟨167, true, (152907/1000000)⟩, ⟨367, true, (193/1600)⟩, ⟨137, true, (84233/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [51, 53, 8], ⟨58, true, (511143/1000000)⟩⟩, ⟨.polynomial 66, [26, 27, 18], ⟨278, true, (84571/200000)⟩⟩, ⟨.polynomial 95, [23, 52, 94], ⟨145, true, (45451/125000)⟩⟩, ⟨.polynomial 68, [95, 93, 8], ⟨156, true, (338907/1000000)⟩⟩, ⟨.polynomial 69, [96, 23, 8], ⟨158, true, (491829/1000000)⟩⟩, ⟨.polynomial 97, [24, 94, 52], ⟨589, true, (18201/50000)⟩⟩, ⟨.polynomial 107, [38, 68, 112, 104, 93], ⟨138, true, (8703/62500)⟩⟩, ⟨.polynomial 98, [39, 13, 10, 104, 30], ⟨36, true, (168159/1000000)⟩⟩]
def state57 : List Endpoint := [⟨36, true, (168159/1000000)⟩, ⟨138, true, (8703/62500)⟩, ⟨589, true, (18201/50000)⟩, ⟨158, true, (491829/1000000)⟩, ⟨156, true, (338907/1000000)⟩, ⟨145, true, (45451/125000)⟩, ⟨278, true, (84571/200000)⟩, ⟨58, true, (511143/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨36, true, (168159/1000000)⟩, ⟨138, true, (8703/62500)⟩, ⟨589, true, (18201/50000)⟩, ⟨158, true, (491829/1000000)⟩, ⟨156, true, (338907/1000000)⟩, ⟨145, true, (45451/125000)⟩, ⟨278, true, (84571/200000)⟩, ⟨58, true, (511143/1000000)⟩, ⟨15, true, (28121/62500)⟩, ⟨47, true, (49323/125000)⟩, ⟨45, true, (219951/500000)⟩, ⟨178, true, (4071/15625)⟩, ⟨167, true, (152907/1000000)⟩, ⟨367, true, (193/1600)⟩, ⟨137, true, (84233/200000)⟩, ⟨568, true, (22403/100000)⟩, ⟨468, true, (131189/1000000)⟩, ⟨27, true, (16501/125000)⟩, ⟨356, false, (43573/100000)⟩, ⟨26, true, (823/8000)⟩, ⟨368, true, (98377/1000000)⟩, ⟨678, true, (154527/1000000)⟩, ⟨67, true, (28911/200000)⟩, ⟨478, true, (131401/1000000)⟩, ⟨137, false, (559259/1000000)⟩, ⟨347, true, (98461/500000)⟩, ⟨236, true, (37837/250000)⟩, ⟨467, true, (157029/1000000)⟩, ⟨456, true, (199967/1000000)⟩, ⟨135, false, (866359/1000000)⟩, ⟨134, false, (159317/250000)⟩, ⟨13, true, (446669/1000000)⟩, ⟨569, true, (300671/1000000)⟩, ⟨139, true, (328953/1000000)⟩, ⟨359, true, (94491/200000)⟩, ⟨59, true, (410737/1000000)⟩, ⟨49, true, (550323/1000000)⟩, ⟨39, true, (4107/8000)⟩, ⟨469, true, (41987/200000)⟩, ⟨56, true, (29387/200000)⟩, ⟨345, true, (133641/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 28, 31, 32, 35, 36, 37, 38, 39, 40, 42, 46, 47, 48, 51, 54, 57, 59, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 71, [40, 1, 70, 69, 30], ⟨358, true, (1631/12500)⟩⟩, ⟨.polynomial 73, [72, 14, 26, 69, 25], ⟨346, true, (63121/500000)⟩⟩, ⟨.polynomial 7, [80, 68, 12, 72, 46], ⟨48, true, (27459/125000)⟩⟩, ⟨.polynomial 8, [74, 69, 73, 8, 47], ⟨148, true, (60563/250000)⟩⟩, ⟨.polynomial 77, [14, 67, 79, 9, 58], ⟨457, true, (113223/1000000)⟩⟩, ⟨.polynomial 78, [80, 8, 12, 68, 59], ⟨578, true, (14133/100000)⟩⟩, ⟨.polynomial 99, [75, 72, 5, 11, 52], ⟨345, true, (67439/500000)⟩⟩, ⟨.polynomial 79, [38, 70, 15, 21, 36], ⟨17, true, (66669/250000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (66669/250000)⟩, ⟨345, true, (67439/500000)⟩, ⟨578, true, (14133/100000)⟩, ⟨457, true, (113223/1000000)⟩, ⟨148, true, (60563/250000)⟩, ⟨48, true, (27459/125000)⟩, ⟨346, true, (63121/500000)⟩, ⟨358, true, (1631/12500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 16, [40, 86, 75, 18, 42, 84, 63], ⟨356, true, (20243/100000)⟩⟩, ⟨.polynomial 111, [77, 44, 76, 17, 42, 48, 67], ⟨169, true, (73233/500000)⟩⟩, ⟨.polynomial 101, [86, 11, 26, 41, 7, 78, 40], ⟨68, true, (144331/1000000)⟩⟩, ⟨.polynomial 82, [50, 44, 43, 42, 46, 79, 40], ⟨69, true, (127449/500000)⟩⟩, ⟨.polynomial 21, [15, 79, 14, 80, 74, 32, 30], ⟨189, true, (40733/200000)⟩⟩, ⟨.polynomial 22, [93, 80, 85, 50, 32, 47, 64], ⟨56, true, (149403/1000000)⟩⟩, ⟨.polynomial 24, [83, 78, 76, 39, 47, 9, 63], ⟨147, true, (79749/500000)⟩⟩, ⟨.polynomial 27, [24, 77, 79, 23, 51, 78, 63], ⟨79, true, (228977/1000000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (228977/1000000)⟩, ⟨147, true, (79749/500000)⟩, ⟨56, true, (149403/1000000)⟩, ⟨189, true, (40733/200000)⟩, ⟨69, true, (127449/500000)⟩, ⟨68, true, (144331/1000000)⟩, ⟨169, true, (73233/500000)⟩, ⟨356, true, (20243/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 102, [43, 78, 80, 20, 54, 79, 64], ⟨679, true, (28969/250000)⟩⟩, ⟨.polynomial 28, [10, 7, 22, 84, 88, 49, 46], ⟨469, true, (106137/500000)⟩⟩, ⟨.polynomial 112, [99, 39, 94, 24, 37, 41, 60], ⟨246, true, (105591/1000000)⟩⟩, ⟨.polynomial 31, [12, 78, 88, 83, 90, 79, 67], ⟨379, true, (207229/1000000)⟩⟩, ⟨.polynomial 113, [23, 84, 16, 80, 86, 79, 68], ⟨789, true, (135773/1000000)⟩⟩, ⟨.polynomial 109, [52, 64, 54], ⟨39, true, (263311/500000)⟩⟩, ⟨.polynomial 110, [22, 44, 35], ⟨37, true, (433339/1000000)⟩⟩, ⟨.polynomial 32, [99, 9, 51], ⟨45, true, (44237/100000)⟩⟩]
def state60 : List Endpoint := [⟨45, true, (44237/100000)⟩, ⟨37, true, (433339/1000000)⟩, ⟨39, true, (263311/500000)⟩, ⟨789, true, (135773/1000000)⟩, ⟨379, true, (207229/1000000)⟩, ⟨246, true, (105591/1000000)⟩, ⟨469, true, (106137/500000)⟩, ⟨679, true, (28969/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 33, [100, 12, 6], ⟨49, true, (140043/250000)⟩⟩, ⟨.polynomial 34, [100, 17, 88], ⟨15, true, (113169/250000)⟩⟩, ⟨.polynomial 87, [12, 15, 41], ⟨58, true, (129441/250000)⟩⟩, ⟨.polynomial 35, [102, 11, 87], ⟨59, true, (414977/1000000)⟩⟩, ⟨.polynomial 36, [54, 100, 19], ⟨235, true, (223389/500000)⟩⟩, ⟨.polynomial 41, [74, 9, 89], ⟨359, true, (236329/500000)⟩⟩, ⟨.polynomial 42, [98, 97, 20], ⟨139, true, (166233/500000)⟩⟩, ⟨.polynomial 90, [55, 11, 72], ⟨139, false, (70743/125000)⟩⟩]
def state61 : List Endpoint := [⟨139, false, (70743/125000)⟩, ⟨139, true, (166233/500000)⟩, ⟨359, true, (236329/500000)⟩, ⟨235, true, (223389/500000)⟩, ⟨59, true, (414977/1000000)⟩, ⟨58, true, (129441/250000)⟩, ⟨15, true, (113169/250000)⟩, ⟨49, true, (140043/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨139, false, (70743/125000)⟩, ⟨139, true, (166233/500000)⟩, ⟨359, true, (236329/500000)⟩, ⟨235, true, (223389/500000)⟩, ⟨59, true, (414977/1000000)⟩, ⟨58, true, (129441/250000)⟩, ⟨15, true, (113169/250000)⟩, ⟨49, true, (140043/250000)⟩, ⟨45, true, (44237/100000)⟩, ⟨37, true, (433339/1000000)⟩, ⟨39, true, (263311/500000)⟩, ⟨789, true, (135773/1000000)⟩, ⟨246, true, (105591/1000000)⟩, ⟨469, true, (106137/500000)⟩, ⟨679, true, (28969/250000)⟩, ⟨147, true, (79749/500000)⟩, ⟨56, true, (149403/1000000)⟩, ⟨189, true, (40733/200000)⟩, ⟨69, true, (127449/500000)⟩, ⟨68, true, (144331/1000000)⟩, ⟨169, true, (73233/500000)⟩, ⟨356, true, (20243/100000)⟩, ⟨17, true, (66669/250000)⟩, ⟨345, true, (67439/500000)⟩, ⟨578, true, (14133/100000)⟩, ⟨457, true, (113223/1000000)⟩, ⟨148, true, (60563/250000)⟩, ⟨48, true, (27459/125000)⟩, ⟨346, true, (63121/500000)⟩, ⟨358, true, (1631/12500)⟩, ⟨36, true, (168159/1000000)⟩, ⟨156, true, (338907/1000000)⟩, ⟨47, true, (49323/125000)⟩, ⟨178, true, (4071/15625)⟩, ⟨167, true, (152907/1000000)⟩, ⟨367, true, (193/1600)⟩, ⟨137, true, (84233/200000)⟩, ⟨27, true, (16501/125000)⟩, ⟨347, true, (98461/500000)⟩, ⟨179, false, (106957/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 41, 43, 44, 45, 46, 49, 57, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [25, 15, 60], ⟨145, true, (365721/1000000)⟩⟩, ⟨.polynomial 91, [26, 62, 58], ⟨459, true, (299223/1000000)⟩⟩, ⟨.polynomial 45, [62, 26, 35], ⟨158, true, (247437/500000)⟩⟩, ⟨.polynomial 104, [61, 60, 17], ⟨569, true, (75469/250000)⟩⟩, ⟨.polynomial 92, [28, 61, 15], ⟨589, true, (370103/1000000)⟩⟩, ⟨.polynomial 48, [8, 52], ⟨234, true, (18179/125000)⟩⟩, ⟨.polynomial 49, [12], ⟨13, true, (113169/250000)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (634279/1000000)⟩⟩]
def state62 : List Endpoint := [⟨134, false, (634279/1000000)⟩, ⟨13, true, (113169/250000)⟩, ⟨234, true, (18179/125000)⟩, ⟨589, true, (370103/1000000)⟩, ⟨569, true, (75469/250000)⟩, ⟨158, true, (247437/500000)⟩, ⟨459, true, (299223/1000000)⟩, ⟨145, true, (365721/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [31], ⟨135, false, (432561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [63, 73, 27, 39, 17, 32, 7], ⟨456, true, (202807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [64, 74, 28, 40, 42, 48, 71], ⟨467, true, (993/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 1, 27, 84, 90, 5, 14], ⟨236, true, (38009/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 72, 34, 84, 87, 35, 80], ⟨347, true, (197811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [64, 73, 35, 85, 6, 4], ⟨137, false, (139381/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [65, 74, 36, 86, 22, 13], ⟨457, true, (113869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 75, 37, 87, 42, 78, 41], ⟨478, true, (3297/25000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (3297/25000)⟩, ⟨457, true, (113869/1000000)⟩, ⟨137, false, (139381/250000)⟩, ⟨347, true, (197811/1000000)⟩, ⟨236, true, (38009/250000)⟩, ⟨467, true, (993/6250)⟩, ⟨456, true, (202807/1000000)⟩, ⟨135, false, (432561/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [67, 76, 38, 88, 21, 13], ⟨578, true, (35673/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [66, 38, 86, 5, 54, 26, 89], ⟨67, true, (145521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [65, 8, 87, 30, 88, 85, 47], ⟨368, true, (19747/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 81, 84, 47, 98, 97, 95], ⟨26, true, (51461/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [11, 51, 85, 41, 11], ⟨356, false, (86643/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 81, 57, 63, 100, 98, 97], ⟨27, true, (8267/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 82, 58, 64, 15, 28], ⟨17, true, (269037/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 57, 58, 88, 16, 32], ⟨36, true, (6809/40000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (6809/40000)⟩, ⟨17, true, (269037/1000000)⟩, ⟨27, true, (8267/62500)⟩, ⟨356, false, (86643/200000)⟩, ⟨26, true, (51461/500000)⟩, ⟨368, true, (19747/200000)⟩, ⟨67, true, (145521/1000000)⟩, ⟨578, true, (35673/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 58, 59, 89, 92, 11], ⟨346, true, (126783/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 59, 60, 90, 92, 51, 9], ⟨468, true, (131777/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [26, 46, 90, 91, 55, 23, 21], ⟨568, true, (28717/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [71, 84, 88, 12, 95, 93, 28], ⟨137, true, (211649/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [72, 85, 89, 13, 3, 49, 92], ⟨367, true, (121123/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [73, 86, 90, 14, 91, 60, 49], ⟨167, true, (4817/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [74, 87, 91, 15, 56, 27, 47], ⟨178, true, (67107/250000)⟩⟩, ⟨.polynomial 94, [7, 13, 2], ⟨37, true, (436869/1000000)⟩⟩]
def state65 : List Endpoint := [⟨37, true, (436869/1000000)⟩, ⟨178, true, (67107/250000)⟩, ⟨167, true, (4817/31250)⟩, ⟨367, true, (121123/1000000)⟩, ⟨137, true, (211649/500000)⟩, ⟨568, true, (28717/125000)⟩, ⟨468, true, (131777/1000000)⟩, ⟨346, true, (126783/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨37, true, (436869/1000000)⟩, ⟨178, true, (67107/250000)⟩, ⟨167, true, (4817/31250)⟩, ⟨367, true, (121123/1000000)⟩, ⟨137, true, (211649/500000)⟩, ⟨568, true, (28717/125000)⟩, ⟨468, true, (131777/1000000)⟩, ⟨17, true, (269037/1000000)⟩, ⟨27, true, (8267/62500)⟩, ⟨356, false, (86643/200000)⟩, ⟨26, true, (51461/500000)⟩, ⟨368, true, (19747/200000)⟩, ⟨67, true, (145521/1000000)⟩, ⟨578, true, (35673/250000)⟩, ⟨457, true, (113869/1000000)⟩, ⟨137, false, (139381/250000)⟩, ⟨347, true, (197811/1000000)⟩, ⟨236, true, (38009/250000)⟩, ⟨467, true, (993/6250)⟩, ⟨456, true, (202807/1000000)⟩, ⟨135, false, (432561/500000)⟩, ⟨134, false, (634279/1000000)⟩, ⟨13, true, (113169/250000)⟩, ⟨569, true, (75469/250000)⟩, ⟨139, true, (166233/500000)⟩, ⟨359, true, (236329/500000)⟩, ⟨59, true, (414977/1000000)⟩, ⟨49, true, (140043/250000)⟩, ⟨39, true, (263311/500000)⟩, ⟨789, true, (135773/1000000)⟩, ⟨469, true, (106137/500000)⟩, ⟨147, true, (79749/500000)⟩, ⟨56, true, (149403/1000000)⟩, ⟨68, true, (144331/1000000)⟩, ⟨345, true, (67439/500000)⟩, ⟨358, true, (1631/12500)⟩, ⟨179, false, (106957/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 33, 34, 36, 39, 42, 43, 45, 47, 48, 51, 55, 61, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 55, [68, 32, 19], ⟨45, true, (44521/100000)⟩⟩, ⟨.polynomial 57, [69, 13, 19], ⟨47, true, (397401/1000000)⟩⟩, ⟨.polynomial 59, [69, 9, 57], ⟨15, true, (455037/1000000)⟩⟩, ⟨.polynomial 60, [35, 36, 8], ⟨58, true, (52347/100000)⟩⟩, ⟨.polynomial 95, [18, 35, 59], ⟨145, true, (366367/1000000)⟩⟩, ⟨.polynomial 68, [60, 58, 7], ⟨156, true, (21259/62500)⟩⟩, ⟨.polynomial 69, [61, 19, 7], ⟨158, true, (12603/25000)⟩⟩, ⟨.polynomial 97, [20, 59, 36], ⟨589, true, (74293/200000)⟩⟩]
def state66 : List Endpoint := [⟨589, true, (74293/200000)⟩, ⟨158, true, (12603/25000)⟩, ⟨156, true, (21259/62500)⟩, ⟨145, true, (366367/1000000)⟩, ⟨58, true, (52347/100000)⟩, ⟨15, true, (455037/1000000)⟩, ⟨47, true, (397401/1000000)⟩, ⟨45, true, (44521/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 107, [30, 43, 77, 69, 58], ⟨138, true, (4407/31250)⟩⟩, ⟨.polynomial 98, [31, 12, 9, 69, 24], ⟨36, true, (85609/500000)⟩⟩, ⟨.polynomial 71, [44, 1, 72, 71, 31], ⟨358, true, (4117/31250)⟩⟩, ⟨.polynomial 73, [74, 14, 27, 71, 26], ⟨346, true, (127171/1000000)⟩⟩, ⟨.polynomial 7, [82, 70, 11, 74, 50], ⟨48, true, (44257/200000)⟩⟩, ⟨.polynomial 8, [76, 71, 75, 8, 51], ⟨148, true, (24309/100000)⟩⟩, ⟨.polynomial 77, [13, 69, 81, 9, 61], ⟨457, true, (2859/25000)⟩⟩, ⟨.polynomial 78, [82, 8, 11, 70, 62], ⟨578, true, (144799/1000000)⟩⟩]
def state67 : List Endpoint := [⟨578, true, (144799/1000000)⟩, ⟨457, true, (2859/25000)⟩, ⟨148, true, (24309/100000)⟩, ⟨48, true, (44257/200000)⟩, ⟨346, true, (127171/1000000)⟩, ⟨358, true, (4117/31250)⟩, ⟨36, true, (85609/500000)⟩, ⟨138, true, (4407/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 99, [77, 74, 5, 11, 56], ⟨345, true, (13587/100000)⟩⟩, ⟨.polynomial 79, [39, 72, 14, 21, 37], ⟨17, true, (67827/250000)⟩⟩, ⟨.polynomial 16, [41, 88, 77, 17, 43, 86, 66], ⟨356, true, (203447/1000000)⟩⟩, ⟨.polynomial 111, [79, 45, 78, 16, 43, 51, 69], ⟨169, true, (148983/1000000)⟩⟩, ⟨.polynomial 101, [88, 11, 26, 42, 7, 80, 41], ⟨68, true, (14717/100000)⟩⟩, ⟨.polynomial 82, [53, 45, 44, 43, 47, 81, 41], ⟨69, true, (129991/500000)⟩⟩, ⟨.polynomial 21, [15, 81, 14, 82, 76, 33, 31], ⟨189, true, (209161/1000000)⟩⟩, ⟨.polynomial 22, [95, 82, 87, 51, 33, 48, 67], ⟨56, true, (18887/125000)⟩⟩]
def state68 : List Endpoint := [⟨56, true, (18887/125000)⟩, ⟨189, true, (209161/1000000)⟩, ⟨69, true, (129991/500000)⟩, ⟨68, true, (14717/100000)⟩, ⟨169, true, (148983/1000000)⟩, ⟨356, true, (203447/1000000)⟩, ⟨17, true, (67827/250000)⟩, ⟨345, true, (13587/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 24, [85, 80, 78, 40, 48, 9, 67], ⟨147, true, (80319/500000)⟩⟩, ⟨.polynomial 27, [23, 79, 81, 22, 52, 80, 67], ⟨79, true, (115947/500000)⟩⟩, ⟨.polynomial 102, [44, 80, 82, 20, 56, 81, 68], ⟨679, true, (58383/500000)⟩⟩, ⟨.polynomial 28, [10, 7, 22, 86, 90, 50, 47], ⟨469, true, (214041/1000000)⟩⟩, ⟨.polynomial 31, [11, 79, 89, 84, 91, 80, 70], ⟨379, true, (6481/31250)⟩⟩, ⟨.polynomial 113, [22, 85, 15, 81, 87, 80, 71], ⟨789, true, (137929/1000000)⟩⟩, ⟨.polynomial 109, [52, 67, 54], ⟨39, true, (268071/500000)⟩⟩, ⟨.polynomial 110, [21, 43, 34], ⟨37, true, (218931/500000)⟩⟩]
def state69 : List Endpoint := [⟨37, true, (218931/500000)⟩, ⟨39, true, (268071/500000)⟩, ⟨789, true, (137929/1000000)⟩, ⟨379, true, (6481/31250)⟩, ⟨469, true, (214041/1000000)⟩, ⟨679, true, (58383/500000)⟩, ⟨79, true, (115947/500000)⟩, ⟨147, true, (80319/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨37, true, (218931/500000)⟩, ⟨39, true, (268071/500000)⟩, ⟨789, true, (137929/1000000)⟩, ⟨379, true, (6481/31250)⟩, ⟨469, true, (214041/1000000)⟩, ⟨679, true, (58383/500000)⟩, ⟨79, true, (115947/500000)⟩, ⟨147, true, (80319/500000)⟩, ⟨56, true, (18887/125000)⟩, ⟨189, true, (209161/1000000)⟩, ⟨69, true, (129991/500000)⟩, ⟨68, true, (14717/100000)⟩, ⟨169, true, (148983/1000000)⟩, ⟨356, true, (203447/1000000)⟩, ⟨17, true, (67827/250000)⟩, ⟨345, true, (13587/100000)⟩, ⟨578, true, (144799/1000000)⟩, ⟨457, true, (2859/25000)⟩, ⟨148, true, (24309/100000)⟩, ⟨48, true, (44257/200000)⟩, ⟨346, true, (127171/1000000)⟩, ⟨358, true, (4117/31250)⟩, ⟨36, true, (85609/500000)⟩, ⟨156, true, (21259/62500)⟩, ⟨47, true, (397401/1000000)⟩, ⟨178, true, (67107/250000)⟩, ⟨167, true, (4817/31250)⟩, ⟨367, true, (121123/1000000)⟩, ⟨137, true, (211649/500000)⟩, ⟨568, true, (28717/125000)⟩, ⟨27, true, (8267/62500)⟩, ⟨137, false, (139381/250000)⟩, ⟨347, true, (197811/1000000)⟩, ⟨236, true, (38009/250000)⟩, ⟨456, true, (202807/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 30, 33, 34, 35, 36, 37, 40, 47, 48, 49, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 32, [67, 8, 34], ⟨45, true, (446903/1000000)⟩⟩, ⟨.polynomial 33, [68, 11, 5], ⟨49, true, (567023/1000000)⟩⟩, ⟨.polynomial 34, [68, 16, 56], ⟨15, true, (114327/250000)⟩⟩, ⟨.polynomial 87, [11, 14, 32], ⟨58, true, (264001/500000)⟩⟩, ⟨.polynomial 35, [70, 10, 55], ⟨59, true, (208947/500000)⟩⟩, ⟨.polynomial 36, [38, 68, 18], ⟨235, true, (448483/1000000)⟩⟩, ⟨.polynomial 41, [44, 9, 57], ⟨359, true, (472821/1000000)⟩⟩, ⟨.polynomial 42, [66, 65, 19], ⟨139, true, (334983/1000000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (334983/1000000)⟩, ⟨359, true, (472821/1000000)⟩, ⟨235, true, (448483/1000000)⟩, ⟨59, true, (208947/500000)⟩, ⟨58, true, (264001/500000)⟩, ⟨15, true, (114327/250000)⟩, ⟨49, true, (567023/1000000)⟩, ⟨45, true, (446903/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 90, [39, 11, 43], ⟨139, false, (282023/500000)⟩⟩, ⟨.polynomial 43, [26, 16, 63], ⟨145, true, (183999/500000)⟩⟩, ⟨.polynomial 91, [27, 65, 61], ⟨459, true, (7509/25000)⟩⟩, ⟨.polynomial 45, [65, 27, 36], ⟨158, true, (506227/1000000)⟩⟩, ⟨.polynomial 104, [64, 63, 17], ⟨569, true, (151383/500000)⟩⟩, ⟨.polynomial 92, [29, 64, 15], ⟨589, true, (23483/62500)⟩⟩, ⟨.polynomial 49, [11], ⟨13, true, (114327/250000)⟩⟩, ⟨.polynomial 50, [5], ⟨134, false, (316001/500000)⟩⟩]
def state71 : List Endpoint := [⟨134, false, (316001/500000)⟩, ⟨13, true, (114327/250000)⟩, ⟨589, true, (23483/62500)⟩, ⟨569, true, (151383/500000)⟩, ⟨158, true, (506227/1000000)⟩, ⟨459, true, (7509/25000)⟩, ⟨145, true, (183999/500000)⟩, ⟨139, false, (282023/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [31], ⟨135, false, (86413/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [65, 75, 27, 39, 16, 32, 6], ⟨456, true, (102417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [66, 76, 28, 40, 42, 50, 73], ⟨467, true, (80057/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 73, 33, 85, 88, 34, 81], ⟨347, true, (198523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 74, 34, 86, 5, 3], ⟨137, false, (556159/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [67, 75, 35, 87, 20, 11], ⟨457, true, (28707/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [68, 76, 36, 88, 41, 79, 40], ⟨478, true, (66113/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 77, 37, 89, 19, 11], ⟨578, true, (72867/500000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (72867/500000)⟩, ⟨478, true, (66113/500000)⟩, ⟨457, true, (28707/250000)⟩, ⟨137, false, (556159/1000000)⟩, ⟨347, true, (198523/1000000)⟩, ⟨467, true, (80057/500000)⟩, ⟨456, true, (102417/500000)⟩, ⟨135, false, (86413/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 53, 35, 32, 97, 18, 88], ⟨236, true, (9543/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [69, 38, 88, 0, 55, 25, 91], ⟨67, true, (146203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 82, 85, 46, 99, 98, 96], ⟨26, true, (102957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 81, 55, 65, 100, 98, 97], ⟨27, true, (33129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 82, 56, 66, 13, 25], ⟨17, true, (273231/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 55, 56, 88, 14, 29], ⟨36, true, (172813/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 56, 57, 89, 92, 10], ⟨346, true, (63801/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 57, 58, 90, 92, 49, 8], ⟨468, true, (66123/500000)⟩⟩]
def state73 : List Endpoint := [⟨468, true, (66123/500000)⟩, ⟨346, true, (63801/500000)⟩, ⟨36, true, (172813/1000000)⟩, ⟨17, true, (273231/1000000)⟩, ⟨27, true, (33129/250000)⟩, ⟨26, true, (102957/1000000)⟩, ⟨67, true, (146203/1000000)⟩, ⟨236, true, (9543/62500)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [23, 44, 90, 91, 53, 20, 18], ⟨568, true, (58429/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [73, 84, 88, 11, 95, 93, 25], ⟨137, true, (212413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [74, 85, 89, 12, 3, 47, 92], ⟨367, true, (121483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [75, 86, 90, 13, 91, 58, 47], ⟨167, true, (77553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [76, 87, 91, 14, 54, 24, 45], ⟨178, true, (274159/1000000)⟩⟩, ⟨.polynomial 94, [7, 11, 2], ⟨37, true, (440499/1000000)⟩⟩, ⟨.polynomial 55, [105, 46, 20], ⟨45, true, (44893/100000)⟩⟩, ⟨.polynomial 57, [106, 13, 20], ⟨47, true, (399317/1000000)⟩⟩]
def state74 : List Endpoint := [⟨47, true, (399317/1000000)⟩, ⟨45, true, (44893/100000)⟩, ⟨37, true, (440499/1000000)⟩, ⟨178, true, (274159/1000000)⟩, ⟨167, true, (77553/500000)⟩, ⟨367, true, (121483/1000000)⟩, ⟨137, true, (212413/500000)⟩, ⟨568, true, (58429/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨47, true, (399317/1000000)⟩, ⟨45, true, (44893/100000)⟩, ⟨37, true, (440499/1000000)⟩, ⟨178, true, (274159/1000000)⟩, ⟨167, true, (77553/500000)⟩, ⟨367, true, (121483/1000000)⟩, ⟨137, true, (212413/500000)⟩, ⟨568, true, (58429/250000)⟩, ⟨468, true, (66123/500000)⟩, ⟨17, true, (273231/1000000)⟩, ⟨27, true, (33129/250000)⟩, ⟨26, true, (102957/1000000)⟩, ⟨67, true, (146203/1000000)⟩, ⟨236, true, (9543/62500)⟩, ⟨578, true, (72867/500000)⟩, ⟨457, true, (28707/250000)⟩, ⟨137, false, (556159/1000000)⟩, ⟨347, true, (198523/1000000)⟩, ⟨467, true, (80057/500000)⟩, ⟨456, true, (102417/500000)⟩, ⟨135, false, (86413/100000)⟩, ⟨134, false, (316001/500000)⟩, ⟨13, true, (114327/250000)⟩, ⟨569, true, (151383/500000)⟩, ⟨139, true, (334983/1000000)⟩, ⟨359, true, (472821/1000000)⟩, ⟨59, true, (208947/500000)⟩, ⟨49, true, (567023/1000000)⟩, ⟨39, true, (268071/500000)⟩, ⟨469, true, (214041/1000000)⟩, ⟨147, true, (80319/500000)⟩, ⟨56, true, (18887/125000)⟩, ⟨68, true, (14717/100000)⟩, ⟨345, true, (13587/100000)⟩, ⟨358, true, (4117/31250)⟩, ⟨179, false, (106957/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 32, 33, 35, 38, 41, 44, 47, 48, 51, 55, 61, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 59, [65, 9, 53], ⟨15, true, (459231/1000000)⟩⟩, ⟨.polynomial 60, [32, 33, 8], ⟨58, true, (265991/500000)⟩⟩, ⟨.polynomial 95, [17, 32, 55], ⟨145, true, (184233/500000)⟩⟩, ⟨.polynomial 68, [56, 54, 7], ⟨156, true, (170553/500000)⟩⟩, ⟨.polynomial 69, [57, 18, 7], ⟨158, true, (512893/1000000)⟩⟩, ⟨.polynomial 107, [27, 39, 72, 64, 53], ⟨138, true, (142373/1000000)⟩⟩, ⟨.polynomial 98, [28, 11, 8, 64, 22], ⟨36, true, (3471/20000)⟩⟩, ⟨.polynomial 71, [40, 1, 67, 66, 28], ⟨358, true, (13273/100000)⟩⟩]
def state75 : List Endpoint := [⟨358, true, (13273/100000)⟩, ⟨36, true, (3471/20000)⟩, ⟨138, true, (142373/1000000)⟩, ⟨158, true, (512893/1000000)⟩, ⟨156, true, (170553/500000)⟩, ⟨145, true, (184233/500000)⟩, ⟨58, true, (265991/500000)⟩, ⟨15, true, (459231/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 73, [69, 13, 25, 66, 24], ⟨346, true, (63941/500000)⟩⟩, ⟨.polynomial 7, [77, 65, 10, 69, 46], ⟨48, true, (13901/62500)⟩⟩, ⟨.polynomial 8, [71, 66, 70, 7, 47], ⟨148, true, (15233/62500)⟩⟩, ⟨.polynomial 77, [12, 64, 76, 8, 56], ⟨457, true, (5759/50000)⟩⟩, ⟨.polynomial 78, [77, 7, 10, 65, 57], ⟨578, true, (73617/500000)⟩⟩, ⟨.polynomial 99, [72, 69, 5, 10, 51], ⟨345, true, (427/3125)⟩⟩, ⟨.polynomial 79, [36, 67, 13, 20, 34], ⟨17, true, (54997/200000)⟩⟩, ⟨.polynomial 16, [38, 83, 72, 16, 40, 81, 61], ⟨356, true, (204177/1000000)⟩⟩]
def state76 : List Endpoint := [⟨356, true, (204177/1000000)⟩, ⟨17, true, (54997/200000)⟩, ⟨345, true, (427/3125)⟩, ⟨578, true, (73617/500000)⟩, ⟨457, true, (5759/50000)⟩, ⟨148, true, (15233/62500)⟩, ⟨48, true, (13901/62500)⟩, ⟨346, true, (63941/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 111, [74, 42, 73, 15, 40, 47, 64], ⟨169, true, (150813/1000000)⟩⟩, ⟨.polynomial 101, [83, 11, 25, 39, 7, 75, 38], ⟨68, true, (14937/100000)⟩⟩, ⟨.polynomial 82, [49, 42, 41, 40, 44, 76, 38], ⟨69, true, (10551/40000)⟩⟩, ⟨.polynomial 22, [89, 76, 81, 47, 30, 44, 61], ⟨56, true, (38079/250000)⟩⟩, ⟨.polynomial 24, [79, 74, 72, 37, 44, 8, 61], ⟨147, true, (161473/1000000)⟩⟩, ⟨.polynomial 27, [21, 73, 75, 20, 48, 74, 61], ⟨79, true, (117011/500000)⟩⟩, ⟨.polynomial 102, [40, 74, 76, 18, 51, 75, 62], ⟨679, true, (117417/1000000)⟩⟩, ⟨.polynomial 28, [9, 6, 20, 80, 84, 46, 43], ⟨469, true, (215381/1000000)⟩⟩]
def state77 : List Endpoint := [⟨469, true, (215381/1000000)⟩, ⟨679, true, (117417/1000000)⟩, ⟨79, true, (117011/500000)⟩, ⟨147, true, (161473/1000000)⟩, ⟨56, true, (38079/250000)⟩, ⟨69, true, (10551/40000)⟩, ⟨68, true, (14937/100000)⟩, ⟨169, true, (150813/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 31, [10, 73, 83, 78, 85, 74, 64], ⟨379, true, (103759/500000)⟩⟩, ⟨.polynomial 113, [20, 79, 14, 75, 81, 74, 65], ⟨789, true, (69737/500000)⟩⟩, ⟨.polynomial 114, [19, 6, 10], ⟨35, true, (530043/1000000)⟩⟩, ⟨.polynomial 109, [49, 63, 51], ⟨39, true, (543291/1000000)⟩⟩, ⟨.polynomial 110, [21, 40, 33], ⟨37, true, (110309/250000)⟩⟩, ⟨.polynomial 32, [95, 9, 48], ⟨45, true, (9003/20000)⟩⟩, ⟨.polynomial 33, [96, 11, 6], ⟨49, true, (143039/250000)⟩⟩, ⟨.polynomial 34, [96, 16, 84], ⟨15, true, (92197/200000)⟩⟩]
def state78 : List Endpoint := [⟨15, true, (92197/200000)⟩, ⟨49, true, (143039/250000)⟩, ⟨45, true, (9003/20000)⟩, ⟨37, true, (110309/250000)⟩, ⟨39, true, (543291/1000000)⟩, ⟨35, true, (530043/1000000)⟩, ⟨789, true, (69737/500000)⟩, ⟨379, true, (103759/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 35, [97, 10, 82], ⟨59, true, (210011/500000)⟩⟩, ⟨.polynomial 36, [46, 95, 17], ⟨235, true, (89973/200000)⟩⟩, ⟨.polynomial 42, [92, 91, 17], ⟨139, true, (336813/1000000)⟩⟩, ⟨.polynomial 90, [51, 10, 70], ⟨139, false, (112511/200000)⟩⟩, ⟨.polynomial 43, [24, 15, 89], ⟨145, true, (369653/1000000)⟩⟩, ⟨.polynomial 91, [25, 91, 87], ⟨459, true, (15059/50000)⟩⟩, ⟨.polynomial 45, [91, 25, 41], ⟨158, true, (514393/1000000)⟩⟩, ⟨.polynomial 104, [90, 89, 16], ⟨569, true, (303417/1000000)⟩⟩]
def state79 : List Endpoint := [⟨569, true, (303417/1000000)⟩, ⟨158, true, (514393/1000000)⟩, ⟨459, true, (15059/50000)⟩, ⟨145, true, (369653/1000000)⟩, ⟨139, false, (112511/200000)⟩, ⟨139, true, (336813/1000000)⟩, ⟨235, true, (89973/200000)⟩, ⟨59, true, (210011/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨569, true, (303417/1000000)⟩, ⟨158, true, (514393/1000000)⟩, ⟨459, true, (15059/50000)⟩, ⟨145, true, (369653/1000000)⟩, ⟨139, false, (112511/200000)⟩, ⟨139, true, (336813/1000000)⟩, ⟨235, true, (89973/200000)⟩, ⟨59, true, (210011/500000)⟩, ⟨15, true, (92197/200000)⟩, ⟨49, true, (143039/250000)⟩, ⟨45, true, (9003/20000)⟩, ⟨37, true, (110309/250000)⟩, ⟨39, true, (543291/1000000)⟩, ⟨35, true, (530043/1000000)⟩, ⟨789, true, (69737/500000)⟩, ⟨379, true, (103759/500000)⟩, ⟨469, true, (215381/1000000)⟩, ⟨147, true, (161473/1000000)⟩, ⟨56, true, (38079/250000)⟩, ⟨69, true, (10551/40000)⟩, ⟨68, true, (14937/100000)⟩, ⟨169, true, (150813/1000000)⟩, ⟨356, true, (204177/1000000)⟩, ⟨17, true, (54997/200000)⟩, ⟨345, true, (427/3125)⟩, ⟨578, true, (73617/500000)⟩, ⟨148, true, (15233/62500)⟩, ⟨48, true, (13901/62500)⟩, ⟨346, true, (63941/500000)⟩, ⟨358, true, (13273/100000)⟩, ⟨36, true, (3471/20000)⟩, ⟨156, true, (170553/500000)⟩, ⟨47, true, (399317/1000000)⟩, ⟨167, true, (77553/500000)⟩, ⟨367, true, (121483/1000000)⟩, ⟨137, true, (212413/500000)⟩, ⟨568, true, (58429/250000)⟩, ⟨27, true, (33129/250000)⟩, ⟨347, true, (198523/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 40, 44, 45, 46, 47, 50, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 92, [25, 53, 14], ⟨589, true, (94927/250000)⟩⟩, ⟨.polynomial 49, [9], ⟨13, true, (92197/200000)⟩⟩, ⟨.polynomial 50, [5], ⟨134, false, (630347/1000000)⟩⟩, ⟨.polynomial 51, [27], ⟨135, false, (2698/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [54, 64, 23, 34, 14, 28, 6], ⟨456, true, (51589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [55, 65, 24, 35, 37, 43, 62], ⟨467, true, (40259/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 62, 29, 74, 77, 30, 70], ⟨347, true, (49769/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [55, 63, 30, 75, 20, 69], ⟨357, true, (172481/1000000)⟩⟩]
def state80 : List Endpoint := [⟨357, true, (172481/1000000)⟩, ⟨347, true, (49769/250000)⟩, ⟨467, true, (40259/250000)⟩, ⟨456, true, (51589/250000)⟩, ⟨135, false, (2698/3125)⟩, ⟨134, false, (630347/1000000)⟩, ⟨13, true, (92197/200000)⟩, ⟨589, true, (94927/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [56, 64, 31, 76, 6, 4], ⟨137, false, (34693/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [57, 65, 32, 77, 19, 12], ⟨457, true, (115519/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 66, 33, 78, 37, 69, 36], ⟨478, true, (5299/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 47, 31, 29, 86, 17, 77], ⟨236, true, (19227/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 34, 77, 0, 49, 23, 80], ⟨67, true, (36681/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 71, 74, 41, 88, 87, 85], ⟨26, true, (102983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 70, 49, 6, 89, 87, 86], ⟨27, true, (66347/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 71, 50, 7, 13, 23], ⟨17, true, (276489/1000000)⟩⟩]
def state81 : List Endpoint := [⟨17, true, (276489/1000000)⟩, ⟨27, true, (66347/500000)⟩, ⟨26, true, (102983/1000000)⟩, ⟨67, true, (36681/250000)⟩, ⟨236, true, (19227/125000)⟩, ⟨478, true, (5299/40000)⟩, ⟨457, true, (115519/1000000)⟩, ⟨137, false, (34693/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 49, 50, 77, 14, 27], ⟨36, true, (174813/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 50, 51, 78, 81, 10], ⟨346, true, (64111/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 51, 52, 79, 81, 44, 7], ⟨468, true, (132601/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [23, 40, 79, 80, 48, 20, 18], ⟨568, true, (47331/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [62, 73, 77, 10, 84, 82, 25], ⟨137, true, (212969/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [63, 74, 78, 11, 3, 43, 81], ⟨367, true, (30437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [64, 75, 79, 12, 80, 53, 43], ⟨167, true, (155823/1000000)⟩⟩, ⟨.polynomial 94, [6, 10, 1], ⟨37, true, (88657/200000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (88657/200000)⟩, ⟨167, true, (155823/1000000)⟩, ⟨367, true, (30437/250000)⟩, ⟨137, true, (212969/500000)⟩, ⟨568, true, (47331/200000)⟩, ⟨468, true, (132601/1000000)⟩, ⟨346, true, (64111/500000)⟩, ⟨36, true, (174813/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨37, true, (88657/200000)⟩, ⟨167, true, (155823/1000000)⟩, ⟨367, true, (30437/250000)⟩, ⟨137, true, (212969/500000)⟩, ⟨568, true, (47331/200000)⟩, ⟨468, true, (132601/1000000)⟩, ⟨17, true, (276489/1000000)⟩, ⟨27, true, (66347/500000)⟩, ⟨26, true, (102983/1000000)⟩, ⟨67, true, (36681/250000)⟩, ⟨236, true, (19227/125000)⟩, ⟨457, true, (115519/1000000)⟩, ⟨137, false, (34693/62500)⟩, ⟨357, true, (172481/1000000)⟩, ⟨347, true, (49769/250000)⟩, ⟨467, true, (40259/250000)⟩, ⟨456, true, (51589/250000)⟩, ⟨135, false, (2698/3125)⟩, ⟨134, false, (630347/1000000)⟩, ⟨13, true, (92197/200000)⟩, ⟨569, true, (303417/1000000)⟩, ⟨139, true, (336813/1000000)⟩, ⟨59, true, (210011/500000)⟩, ⟨49, true, (143039/250000)⟩, ⟨39, true, (543291/1000000)⟩, ⟨379, true, (103759/500000)⟩, ⟨469, true, (215381/1000000)⟩, ⟨147, true, (161473/1000000)⟩, ⟨56, true, (38079/250000)⟩, ⟨345, true, (427/3125)⟩, ⟨358, true, (13273/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 31, 33, 36, 39, 40, 41, 42, 48, 53, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 55, [61, 28, 16], ⟨45, true, (56459/125000)⟩⟩, ⟨.polynomial 57, [62, 10, 16], ⟨47, true, (10019/25000)⟩⟩, ⟨.polynomial 59, [62, 8, 50], ⟨15, true, (462489/1000000)⟩⟩, ⟨.polynomial 115, [16, 28, 48], ⟨359, true, (472999/1000000)⟩⟩, ⟨.polynomial 95, [15, 31, 52], ⟨145, true, (46249/125000)⟩⟩, ⟨.polynomial 68, [53, 51, 6], ⟨156, true, (341823/1000000)⟩⟩, ⟨.polynomial 107, [25, 36, 68, 60, 49], ⟨138, true, (35861/250000)⟩⟩, ⟨.polynomial 98, [26, 9, 7, 60, 19], ⟨36, true, (10961/62500)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (10961/62500)⟩, ⟨138, true, (35861/250000)⟩, ⟨156, true, (341823/1000000)⟩, ⟨145, true, (46249/125000)⟩, ⟨359, true, (472999/1000000)⟩, ⟨15, true, (462489/1000000)⟩, ⟨47, true, (10019/25000)⟩, ⟨45, true, (56459/125000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 71, [37, 1, 63, 62, 26], ⟨358, true, (26697/200000)⟩⟩, ⟨.polynomial 73, [65, 11, 23, 62, 21], ⟨346, true, (128429/1000000)⟩⟩, ⟨.polynomial 7, [73, 61, 9, 65, 42], ⟨48, true, (223249/1000000)⟩⟩, ⟨.polynomial 77, [10, 59, 71, 6, 51], ⟨457, true, (115781/1000000)⟩⟩, ⟨.polynomial 99, [66, 63, 3, 7, 45], ⟨345, true, (137221/1000000)⟩⟩, ⟨.polynomial 79, [32, 61, 10, 16, 30], ⟨17, true, (11113/40000)⟩⟩, ⟨.polynomial 16, [34, 77, 66, 13, 10, 75, 55], ⟨356, true, (2559/12500)⟩⟩, ⟨.polynomial 111, [68, 37, 67, 12, 36, 43, 58], ⟨169, true, (152169/1000000)⟩⟩]
def state84 : List Endpoint := [⟨169, true, (152169/1000000)⟩, ⟨356, true, (2559/12500)⟩, ⟨17, true, (11113/40000)⟩, ⟨345, true, (137221/1000000)⟩, ⟨457, true, (115781/1000000)⟩, ⟨48, true, (223249/1000000)⟩, ⟨346, true, (128429/1000000)⟩, ⟨358, true, (26697/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 100, [70, 24, 13, 26, 35, 73, 59], ⟨126, true, (42323/200000)⟩⟩, ⟨.polynomial 101, [78, 10, 22, 36, 6, 70, 35], ⟨68, true, (75537/500000)⟩⟩, ⟨.polynomial 82, [46, 39, 38, 37, 40, 71, 35], ⟨69, true, (16667/62500)⟩⟩, ⟨.polynomial 22, [84, 71, 76, 43, 27, 15, 56], ⟨56, true, (3831/25000)⟩⟩, ⟨.polynomial 24, [74, 69, 67, 34, 41, 8, 56], ⟨147, true, (162091/1000000)⟩⟩, ⟨.polynomial 27, [19, 68, 70, 18, 44, 69, 56], ⟨79, true, (58909/250000)⟩⟩, ⟨.polynomial 102, [37, 69, 71, 16, 48, 70, 57], ⟨679, true, (58953/500000)⟩⟩, ⟨.polynomial 28, [10, 7, 18, 75, 79, 43, 40], ⟨469, true, (216381/1000000)⟩⟩]
def state85 : List Endpoint := [⟨469, true, (216381/1000000)⟩, ⟨679, true, (58953/500000)⟩, ⟨79, true, (58909/250000)⟩, ⟨147, true, (162091/1000000)⟩, ⟨56, true, (3831/25000)⟩, ⟨69, true, (16667/62500)⟩, ⟨68, true, (75537/500000)⟩, ⟨126, true, (42323/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 31, [11, 68, 78, 73, 80, 69, 59], ⟨379, true, (207613/1000000)⟩⟩, ⟨.polynomial 114, [17, 5, 10], ⟨35, true, (66667/125000)⟩⟩, ⟨.polynomial 109, [45, 57, 47], ⟨39, true, (274399/500000)⟩⟩, ⟨.polynomial 110, [19, 36, 29], ⟨37, true, (55481/125000)⟩⟩, ⟨.polynomial 32, [89, 8, 44], ⟨45, true, (113149/250000)⟩⟩, ⟨.polynomial 33, [90, 10, 5], ⟨49, true, (576053/1000000)⟩⟩, ⟨.polynomial 34, [90, 16, 78], ⟨15, true, (18553/40000)⟩⟩, ⟨.polynomial 35, [91, 9, 76], ⟨59, true, (105409/250000)⟩⟩]
def state86 : List Endpoint := [⟨59, true, (105409/250000)⟩, ⟨15, true, (18553/40000)⟩, ⟨49, true, (576053/1000000)⟩, ⟨45, true, (113149/250000)⟩, ⟨37, true, (55481/125000)⟩, ⟨39, true, (274399/500000)⟩, ⟨35, true, (66667/125000)⟩, ⟨379, true, (207613/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 36, [42, 89, 17], ⟨235, true, (28221/62500)⟩⟩, ⟨.polynomial 42, [86, 85, 17], ⟨139, true, (338169/1000000)⟩⟩, ⟨.polynomial 43, [22, 13, 82], ⟨145, true, (46359/125000)⟩⟩, ⟨.polynomial 91, [23, 84, 80], ⟨459, true, (301781/1000000)⟩⟩, ⟨.polynomial 104, [82, 81, 13], ⟨569, true, (151953/500000)⟩⟩, ⟨.polynomial 49, [6], ⟨13, true, (18553/40000)⟩⟩, ⟨.polynomial 50, [3], ⟨134, false, (78641/125000)⟩⟩, ⟨.polynomial 51, [26], ⟨135, false, (862779/1000000)⟩⟩]
def state87 : List Endpoint := [⟨135, false, (862779/1000000)⟩, ⟨134, false, (78641/125000)⟩, ⟨13, true, (18553/40000)⟩, ⟨569, true, (151953/500000)⟩, ⟨459, true, (301781/1000000)⟩, ⟨145, true, (46359/125000)⟩, ⟨139, true, (338169/1000000)⟩, ⟨235, true, (28221/62500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨135, false, (862779/1000000)⟩, ⟨134, false, (78641/125000)⟩, ⟨13, true, (18553/40000)⟩, ⟨569, true, (151953/500000)⟩, ⟨459, true, (301781/1000000)⟩, ⟨145, true, (46359/125000)⟩, ⟨139, true, (338169/1000000)⟩, ⟨235, true, (28221/62500)⟩, ⟨59, true, (105409/250000)⟩, ⟨15, true, (18553/40000)⟩, ⟨49, true, (576053/1000000)⟩, ⟨45, true, (113149/250000)⟩, ⟨37, true, (55481/125000)⟩, ⟨39, true, (274399/500000)⟩, ⟨35, true, (66667/125000)⟩, ⟨379, true, (207613/1000000)⟩, ⟨469, true, (216381/1000000)⟩, ⟨147, true, (162091/1000000)⟩, ⟨56, true, (3831/25000)⟩, ⟨69, true, (16667/62500)⟩, ⟨68, true, (75537/500000)⟩, ⟨126, true, (42323/200000)⟩, ⟨169, true, (152169/1000000)⟩, ⟨356, true, (2559/12500)⟩, ⟨17, true, (11113/40000)⟩, ⟨345, true, (137221/1000000)⟩, ⟨346, true, (128429/1000000)⟩, ⟨358, true, (26697/200000)⟩, ⟨36, true, (10961/62500)⟩, ⟨156, true, (341823/1000000)⟩, ⟨47, true, (10019/25000)⟩, ⟨167, true, (155823/1000000)⟩, ⟨367, true, (30437/250000)⟩, ⟨137, true, (212969/500000)⟩, ⟨568, true, (47331/200000)⟩, ⟨27, true, (66347/500000)⟩, ⟨26, true, (102983/1000000)⟩, ⟨347, true, (49769/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 38, 41, 42, 43, 44, 47, 48, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [49, 58, 19, 28, 11, 25, 4], ⟨456, true, (103757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,7, false⟩, [50, 59, 20, 29, 31, 38, 56], ⟨467, true, (80873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 56, 26, 68, 38, 65, 23], ⟨267, true, (1389/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 57, 27, 69, 72, 28, 65], ⟨347, true, (199493/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [51, 58, 28, 70, 18, 64], ⟨357, true, (34589/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [52, 59, 29, 71, 7, 5], ⟨137, false, (554271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [53, 60, 30, 72, 17, 11], ⟨457, true, (23207/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 41, 27, 25, 80, 14, 71], ⟨236, true, (154797/1000000)⟩⟩]
def state88 : List Endpoint := [⟨236, true, (154797/1000000)⟩, ⟨457, true, (23207/200000)⟩, ⟨137, false, (554271/1000000)⟩, ⟨357, true, (34589/200000)⟩, ⟨347, true, (199493/1000000)⟩, ⟨267, true, (1389/12500)⟩, ⟨467, true, (80873/500000)⟩, ⟨456, true, (103757/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 31, 71, 0, 43, 20, 74], ⟨67, true, (36781/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 65, 68, 35, 82, 81, 79], ⟨26, true, (103003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [10, 64, 43, 5, 12, 19], ⟨17, true, (139489/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 42, 43, 70, 13, 23], ⟨36, true, (176353/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 43, 44, 71, 74, 8], ⟨346, true, (8043/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [54, 64, 68, 6, 75, 73, 19], ⟨137, true, (426761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [55, 65, 69, 7, 1, 37, 72], ⟨367, true, (121947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [56, 66, 70, 8, 71, 44, 37], ⟨167, true, (156359/1000000)⟩⟩]
def state89 : List Endpoint := [⟨167, true, (156359/1000000)⟩, ⟨367, true, (121947/1000000)⟩, ⟨137, true, (426761/1000000)⟩, ⟨346, true, (8043/62500)⟩, ⟨36, true, (176353/1000000)⟩, ⟨17, true, (139489/500000)⟩, ⟨26, true, (103003/1000000)⟩, ⟨67, true, (36781/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 94, [4, 7, 1], ⟨37, true, (27839/62500)⟩⟩, ⟨.polynomial 55, [84, 35, 16], ⟨45, true, (226877/500000)⟩⟩, ⟨.polynomial 57, [85, 9, 16], ⟨47, true, (40187/100000)⟩⟩, ⟨.polynomial 59, [85, 8, 73], ⟨15, true, (232489/500000)⟩⟩, ⟨.polynomial 63, [12, 17, 5], ⟨237, true, (48483/125000)⟩⟩, ⟨.polynomial 115, [16, 36, 72], ⟨359, true, (236779/500000)⟩⟩, ⟨.polynomial 95, [15, 39, 76], ⟨145, true, (185563/500000)⟩⟩, ⟨.polynomial 96, [16, 78, 74], ⟨459, true, (60407/200000)⟩⟩]
def state90 : List Endpoint := [⟨459, true, (60407/200000)⟩, ⟨145, true, (185563/500000)⟩, ⟨359, true, (236779/500000)⟩, ⟨237, true, (48483/125000)⟩, ⟨15, true, (232489/500000)⟩, ⟨47, true, (40187/100000)⟩, ⟨45, true, (226877/500000)⟩, ⟨37, true, (27839/62500)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨459, true, (60407/200000)⟩, ⟨145, true, (185563/500000)⟩, ⟨359, true, (236779/500000)⟩, ⟨237, true, (48483/125000)⟩, ⟨15, true, (232489/500000)⟩, ⟨47, true, (40187/100000)⟩, ⟨45, true, (226877/500000)⟩, ⟨37, true, (27839/62500)⟩, ⟨167, true, (156359/1000000)⟩, ⟨367, true, (121947/1000000)⟩, ⟨137, true, (426761/1000000)⟩, ⟨26, true, (103003/1000000)⟩, ⟨236, true, (154797/1000000)⟩, ⟨137, false, (554271/1000000)⟩, ⟨347, true, (199493/1000000)⟩, ⟨467, true, (80873/500000)⟩, ⟨456, true, (103757/500000)⟩, ⟨135, false, (862779/1000000)⟩, ⟨134, false, (78641/125000)⟩, ⟨13, true, (18553/40000)⟩, ⟨569, true, (151953/500000)⟩, ⟨139, true, (338169/1000000)⟩, ⟨59, true, (105409/250000)⟩, ⟨49, true, (576053/1000000)⟩, ⟨39, true, (274399/500000)⟩, ⟨469, true, (216381/1000000)⟩, ⟨56, true, (3831/25000)⟩, ⟨345, true, (137221/1000000)⟩, ⟨358, true, (26697/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (13076912331/15750250000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨145, false, (35549081/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18, 20, 22, 23, 24, 25, 26, 27, 30, 32, 34, 37, 40, 42, 49, 51, 62, 63, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 68, [42, 40, 8], ⟨156, true, (342359/1000000)⟩⟩, ⟨.polynomial 107, [20, 29, 56, 48, 39], ⟨138, true, (72137/500000)⟩⟩, ⟨.polynomial 98, [21, 11, 9, 48, 15], ⟨36, true, (11049/62500)⟩⟩, ⟨.polynomial 71, [30, 1, 51, 50, 21], ⟨358, true, (134057/1000000)⟩⟩, ⟨.polynomial 72, [31, 25, 53, 6, 21], ⟨349, true, (291711/1000000)⟩⟩, ⟨.polynomial 8, [54, 49, 53, 6, 35], ⟨148, true, (244537/1000000)⟩⟩, ⟨.polynomial 75, [54, 6, 1, 50, 36], ⟨489, true, (45113/250000)⟩⟩, ⟨.polynomial 77, [13, 49, 60, 8, 43], ⟨457, true, (58117/500000)⟩⟩]
def state91 : List Endpoint := [⟨457, true, (58117/500000)⟩, ⟨489, true, (45113/250000)⟩, ⟨148, true, (244537/1000000)⟩, ⟨349, true, (291711/1000000)⟩, ⟨358, true, (134057/1000000)⟩, ⟨36, true, (11049/62500)⟩, ⟨138, true, (72137/500000)⟩, ⟨156, true, (342359/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 99, [55, 52, 4, 9, 39], ⟨345, true, (137659/1000000)⟩⟩, ⟨.polynomial 79, [28, 51, 13, 19, 26], ⟨17, true, (27999/100000)⟩⟩, ⟨.polynomial 11, [59, 51, 31, 11, 27], ⟨149, true, (192189/1000000)⟩⟩, ⟨.polynomial 16, [31, 67, 56, 17, 13, 65, 48], ⟨356, true, (102589/500000)⟩⟩, ⟨.polynomial 111, [58, 34, 57, 16, 33, 38, 50], ⟨169, true, (38299/250000)⟩⟩, ⟨.polynomial 100, [60, 24, 17, 25, 32, 63, 51], ⟨126, true, (21289/100000)⟩⟩, ⟨.polynomial 82, [40, 35, 34, 33, 36, 60, 31], ⟨69, true, (268889/1000000)⟩⟩, ⟨.polynomial 22, [73, 60, 65, 39, 26, 17, 50], ⟨56, true, (154009/1000000)⟩⟩]
def state92 : List Endpoint := [⟨56, true, (154009/1000000)⟩, ⟨69, true, (268889/1000000)⟩, ⟨126, true, (21289/100000)⟩, ⟨169, true, (38299/250000)⟩, ⟨356, true, (102589/500000)⟩, ⟨149, true, (192189/1000000)⟩, ⟨17, true, (27999/100000)⟩, ⟨345, true, (137659/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 24, [63, 59, 57, 30, 37, 8, 50], ⟨147, true, (81277/500000)⟩⟩, ⟨.polynomial 27, [22, 58, 60, 21, 40, 59, 50], ⟨79, true, (236867/1000000)⟩⟩, ⟨.polynomial 102, [33, 59, 61, 17, 43, 60, 51], ⟨679, true, (4731/40000)⟩⟩, ⟨.polynomial 28, [10, 6, 20, 64, 68, 39, 36], ⟨469, true, (13571/62500)⟩⟩, ⟨.polynomial 114, [17, 4, 8], ⟨35, true, (535971/1000000)⟩⟩, ⟨.polynomial 109, [40, 50, 42], ⟨39, true, (276497/500000)⟩⟩, ⟨.polynomial 32, [76, 6, 38], ⟨45, true, (454523/1000000)⟩⟩, ⟨.polynomial 33, [77, 8, 3], ⟨49, true, (23161/40000)⟩⟩]
def state93 : List Endpoint := [⟨49, true, (23161/40000)⟩, ⟨45, true, (454523/1000000)⟩, ⟨39, true, (276497/500000)⟩, ⟨35, true, (535971/1000000)⟩, ⟨469, true, (13571/62500)⟩, ⟨679, true, (4731/40000)⟩, ⟨79, true, (236867/1000000)⟩, ⟨147, true, (81277/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨49, true, (23161/40000)⟩, ⟨45, true, (454523/1000000)⟩, ⟨39, true, (276497/500000)⟩, ⟨35, true, (535971/1000000)⟩, ⟨679, true, (4731/40000)⟩, ⟨79, true, (236867/1000000)⟩, ⟨147, true, (81277/500000)⟩, ⟨126, true, (21289/100000)⟩, ⟨169, true, (38299/250000)⟩, ⟨356, true, (102589/500000)⟩, ⟨149, true, (192189/1000000)⟩, ⟨17, true, (27999/100000)⟩, ⟨345, true, (137659/1000000)⟩, ⟨457, true, (58117/500000)⟩, ⟨489, true, (45113/250000)⟩, ⟨148, true, (244537/1000000)⟩, ⟨156, true, (342359/1000000)⟩, ⟨237, true, (48483/125000)⟩, ⟨167, true, (156359/1000000)⟩, ⟨367, true, (121947/1000000)⟩, ⟨137, true, (426761/1000000)⟩, ⟨26, true, (103003/1000000)⟩, ⟨236, true, (154797/1000000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 27, 32, 33, 34, 35, 36, 56, 60, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 34, [38, 11, 28], ⟨15, true, (46599/100000)⟩⟩, ⟨.polynomial 35, [39, 6, 26], ⟨59, true, (422867/1000000)⟩⟩, ⟨.polynomial 36, [24, 37, 11], ⟨235, true, (18119/40000)⟩⟩, ⟨.polynomial 42, [34, 33, 11], ⟨139, true, (84799/250000)⟩⟩, ⟨.polynomial 43, [17, 10, 32], ⟨145, true, (92947/250000)⟩⟩, ⟨.polynomial 91, [18, 34, 30], ⟨459, true, (151117/500000)⟩⟩, ⟨.polynomial 104, [32, 31, 10], ⟨569, true, (12171/40000)⟩⟩, ⟨.polynomial 49, [6], ⟨13, true, (46599/100000)⟩⟩]
def state94 : List Endpoint := [⟨13, true, (46599/100000)⟩, ⟨569, true, (12171/40000)⟩, ⟨459, true, (151117/500000)⟩, ⟨145, true, (92947/250000)⟩, ⟨139, true, (84799/250000)⟩, ⟨235, true, (18119/40000)⟩, ⟨59, true, (422867/1000000)⟩, ⟨15, true, (46599/100000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 50, [3], ⟨134, false, (157053/250000)⟩⟩, ⟨.polynomial 51, [21], ⟨135, false, (862341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [34, 38, 21, 48, 31, 45, 17], ⟨267, true, (111303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 39, 22, 49, 51, 23, 45], ⟨347, true, (3122/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [36, 40, 23, 50, 15, 44], ⟨357, true, (43329/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [37, 41, 24, 51, 5, 3], ⟨137, false, (553651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [38, 42, 25, 52, 15, 9], ⟨457, true, (29109/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [5, 31, 46, 24, 7, 14], ⟨16, true, (117629/500000)⟩⟩]
def state95 : List Endpoint := [⟨16, true, (117629/500000)⟩, ⟨457, true, (29109/250000)⟩, ⟨137, false, (553651/1000000)⟩, ⟨357, true, (43329/250000)⟩, ⟨347, true, (3122/15625)⟩, ⟨267, true, (111303/1000000)⟩, ⟨135, false, (862341/1000000)⟩, ⟨134, false, (157053/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [6, 44, 36, 3, 8, 15], ⟨17, true, (280867/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 35, 36, 48, 51, 5], ⟨346, true, (129041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [41, 43, 47, 3, 52, 50, 14], ⟨137, true, (85477/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [42, 44, 48, 4, 1, 28, 49], ⟨367, true, (61053/500000)⟩⟩]
def state96 : List Endpoint := [⟨367, true, (61053/500000)⟩, ⟨137, true, (85477/200000)⟩, ⟨346, true, (129041/1000000)⟩, ⟨17, true, (280867/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-276497/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-46599/100000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-23161/40000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-422867/1000000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-46599/100000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-18119/40000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((157053/250000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-84799/250000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-45113/250000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-244537/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-192189/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-12171/40000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-117629/500000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-342359/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-280867/1000000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-85477/200000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-111303/1000000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-61053/500000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-81277/500000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor38 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((348883/500000),[]), (1,[3, 12])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2]),(-1,[4])]
def factor42 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-48483/125000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (276497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((276497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (46599/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((46599/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (23161/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((23161/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (422867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((422867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (46599/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((46599/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (18119/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((18119/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨134, false, (157053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((157053/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (84799/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((84799/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (45113/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((45113/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (244537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((244537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (192189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((192189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (12171/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((12171/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (117629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((117629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (342359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((342359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (280867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((280867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (85477/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((85477/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (111303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((111303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (61053/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((61053/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (81277/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((81277/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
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
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (151117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((151117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨237, true, (48483/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((48483/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((13979/100000),(136061/500000)), ((26457/200000),(18093/62500)), ((341819/500000),(94709/125000)), ((433757/1000000),(261783/500000)), ((341819/500000),(94709/125000)), ((72459/100000),(421407/500000)), ((414243/1000000),(266159/500000)), ((5406/15625),(517211/1000000)), ((46467/100000),(541461/1000000)), ((797959/1000000),(168279/200000)), ((444263/500000),1), ((13979/100000),(229599/1000000)), ((8301/50000),(63363/250000)), ((112351/125000),(977807/1000000))]

def box0 : Box := [((31/251),(172421/500000)), ((31/251),(103927/200000)), ((309427/500000),(220/251)), ((23343/55000),(220/251)), ((302979/500000),(220/251)), ((327579/500000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(197021/500000)), ((147939/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(562947/1000000)⟩, ⟨0,13,true,(686453/1000000)⟩, ⟨1,0,false,(172421/500000)⟩, ⟨1,2,true,(309427/500000)⟩, ⟨1,5,true,(327579/500000)⟩, ⟨2,13,true,(147939/200000)⟩, ⟨3,4,true,(302979/500000)⟩, ⟨3,12,false,(197021/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(172421/500000)), ((31/251),(2647/6250)), ((309427/500000),(220/251)), ((23343/55000),(19513/31250)), ((309427/500000),(220/251)), ((327579/500000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((155733/200000),1), ((31/251),(435673/1000000)), ((31/251),(197021/500000)), ((30257/40000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(309427/500000)⟩, ⟨5,1,false,(2647/6250)⟩, ⟨6,10,true,(155733/200000)⟩, ⟨7,3,false,(19513/31250)⟩, ⟨8,13,true,(186903/250000)⟩, ⟨9,11,false,(513381/1000000)⟩, ⟨10,11,false,(435673/1000000)⟩, ⟨11,13,true,(30257/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(172421/500000)), ((31/251),(2647/6250)), ((309427/500000),(220/251)), ((23343/55000),(19513/31250)), ((309427/500000),(220/251)), ((327579/500000),(220/251)), ((67271/200000),(693863/1000000)), ((292127/1000000),(291833/500000)), ((373003/1000000),(161721/250000)), ((650907/1000000),(432671/500000)), ((155733/200000),1), ((31/251),(435673/1000000)), ((31/251),(197021/500000)), ((809853/1000000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(809853/1000000)⟩, ⟨13,7,false,(59591/100000)⟩, ⟨14,6,true,(19527/62500)⟩, ⟨15,7,false,(291833/500000)⟩, ⟨16,8,true,(373003/1000000)⟩, ⟨17,9,true,(650907/1000000)⟩, ⟨18,9,false,(432671/500000)⟩, ⟨19,6,true,(67271/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(172421/500000)), ((31/251),(2647/6250)), ((309427/500000),(407169/500000)), ((23343/55000),(19513/31250)), ((309427/500000),(220/251)), ((327579/500000),(220/251)), ((373887/1000000),(63021/100000)), ((317719/1000000),(291833/500000)), ((373003/1000000),(158933/250000)), ((172677/250000),(432671/500000)), ((155733/200000),1), ((31/251),(435673/1000000)), ((31/251),(197021/500000)), ((809853/1000000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(328937/500000)⟩, ⟨21,9,true,(13369/20000)⟩, ⟨22,8,false,(158933/250000)⟩, ⟨23,7,true,(317719/1000000)⟩, ⟨24,6,true,(373887/1000000)⟩, ⟨25,6,false,(63021/100000)⟩, ⟨26,9,true,(172677/250000)⟩, ⟨27,2,false,(407169/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((67491/500000),(172421/500000)), ((62679/500000),(101061/250000)), ((309427/500000),(407169/500000)), ((106329/250000),(19513/31250)), ((309427/500000),(407169/500000)), ((327579/500000),(43269/50000)), ((373887/1000000),(63021/100000)), ((317719/1000000),(291833/500000)), ((373003/1000000),(158933/250000)), ((172677/250000),(432671/500000)), ((155733/200000),1), ((31/251),(5944/15625)), ((62679/500000),(197021/500000)), ((809853/1000000),1)]
def cutGroup4 : List Cut := [⟨27,11,false,(5944/15625)⟩, ⟨28,4,false,(407169/500000)⟩, ⟨29,5,false,(43269/50000)⟩, ⟨30,12,true,(62679/500000)⟩, ⟨31,1,true,(62679/500000)⟩, ⟨32,1,false,(101061/250000)⟩, ⟨32,3,true,(106329/250000)⟩, ⟨33,0,true,(67491/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67491/500000),(293149/1000000)), ((127327/1000000),(101061/250000)), ((318997/500000),(407169/500000)), ((106329/250000),(19513/31250)), ((318997/500000),(407169/500000)), ((707213/1000000),(43269/50000)), ((373887/1000000),(63021/100000)), ((317719/1000000),(291833/500000)), ((373003/1000000),(158933/250000)), ((172677/250000),(432671/500000)), ((155733/200000),1), ((135369/1000000),(5944/15625)), ((127327/1000000),(65097/200000)), ((809853/1000000),1)]
def cutGroup5 : List Cut := [⟨34,1,true,(127327/1000000)⟩, ⟨1,0,false,(293149/1000000)⟩, ⟨1,2,true,(318997/500000)⟩, ⟨1,5,true,(707213/1000000)⟩, ⟨3,12,false,(65097/200000)⟩, ⟨4,4,true,(318997/500000)⟩, ⟨35,12,true,(127327/1000000)⟩, ⟨36,11,true,(135369/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67491/500000),(293149/1000000)), ((127327/1000000),(361363/1000000)), ((318997/500000),(161967/200000)), ((106329/250000),(304831/500000)), ((161511/250000),(407169/500000)), ((707213/1000000),(43269/50000)), ((373887/1000000),(63021/100000)), ((317719/1000000),(291833/500000)), ((373003/1000000),(158933/250000)), ((172677/250000),(432671/500000)), ((865413/1000000),1), ((135369/1000000),(73503/200000)), ((2887/20000),(65097/200000)), ((841819/1000000),1)]
def cutGroup6 : List Cut := [⟨5,1,false,(361363/1000000)⟩, ⟨6,2,false,(161967/200000)⟩, ⟨6,10,true,(865413/1000000)⟩, ⟨6,11,false,(73503/200000)⟩, ⟨7,3,false,(304831/500000)⟩, ⟨37,4,true,(161511/250000)⟩, ⟨8,12,true,(2887/20000)⟩, ⟨8,13,true,(841819/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67491/500000),(293149/1000000)), ((127327/1000000),(361363/1000000)), ((318997/500000),(161967/200000)), ((106329/250000),(592731/1000000)), ((161511/250000),(407169/500000)), ((707213/1000000),(107649/125000)), ((373887/1000000),(63021/100000)), ((317719/1000000),(545851/1000000)), ((107/250),(158933/250000)), ((172677/250000),(855353/1000000)), ((865413/1000000),1), ((135369/1000000),(73503/200000)), ((2887/20000),(65097/200000)), ((174663/200000),1)]
def cutGroup7 : List Cut := [⟨38,3,false,(592731/1000000)⟩, ⟨12,5,false,(107649/125000)⟩, ⟨12,13,true,(174663/200000)⟩, ⟨13,7,false,(545851/1000000)⟩, ⟨39,9,false,(107649/125000)⟩, ⟨16,8,true,(386757/1000000)⟩, ⟨17,8,true,(107/250)⟩, ⟨18,9,false,(855353/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((67491/500000),(293149/1000000)), ((127327/1000000),(361363/1000000)), ((318997/500000),(161967/200000)), ((106329/250000),(592731/1000000)), ((161511/250000),(407169/500000)), ((707213/1000000),(107649/125000)), ((98723/250000),(110767/200000)), ((168267/500000),(545851/1000000)), ((107/250),(285327/500000)), ((703821/1000000),(855353/1000000)), ((865413/1000000),1), ((135369/1000000),(73503/200000)), ((2887/20000),(65097/200000)), ((174663/200000),1)]
def cutGroup8 : List Cut := [⟨20,6,false,(60241/100000)⟩, ⟨40,8,false,(633101/1000000)⟩, ⟨21,9,true,(691297/1000000)⟩, ⟨22,8,false,(285327/500000)⟩, ⟨22,9,true,(703821/1000000)⟩, ⟨23,7,true,(168267/500000)⟩, ⟨24,6,true,(98723/250000)⟩, ⟨25,6,false,(110767/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((68131/500000),(293149/1000000)), ((127327/1000000),(361363/1000000)), ((161511/250000),(796263/1000000)), ((106329/250000),(592731/1000000)), ((161511/250000),(796263/1000000)), ((707213/1000000),(107649/125000)), ((98723/250000),(110767/200000)), ((168267/500000),(545851/1000000)), ((107/250),(285327/500000)), ((758801/1000000),(855353/1000000)), ((865413/1000000),1), ((68131/500000),(329987/1000000)), ((2887/20000),(65097/200000)), ((174663/200000),1)]
def cutGroup9 : List Cut := [⟨26,9,true,(758801/1000000)⟩, ⟨41,2,true,(161511/250000)⟩, ⟨41,4,false,(161967/200000)⟩, ⟨42,0,true,(68131/500000)⟩, ⟨43,11,true,(68131/500000)⟩, ⟨27,2,false,(796263/1000000)⟩, ⟨27,11,false,(329987/1000000)⟩, ⟨28,4,false,(796263/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((139369/1000000),(136061/500000)), ((129531/1000000),(361363/1000000)), ((324517/500000),(796263/1000000)), ((213541/500000),(592731/1000000)), ((161511/250000),(796263/1000000)), ((72459/100000),(857343/1000000)), ((98723/250000),(110767/200000)), ((168267/500000),(545851/1000000)), ((107/250),(285327/500000)), ((758801/1000000),(855353/1000000)), ((865413/1000000),1), ((68131/500000),(329987/1000000)), ((2887/20000),(65097/200000)), ((174663/200000),1)]
def cutGroup10 : List Cut := [⟨29,5,false,(857343/1000000)⟩, ⟨31,1,true,(128973/1000000)⟩, ⟨32,3,true,(213541/500000)⟩, ⟨33,0,true,(139369/1000000)⟩, ⟨34,1,true,(129531/1000000)⟩, ⟨1,0,false,(136061/500000)⟩, ⟨1,2,true,(324517/500000)⟩, ⟨1,5,true,(72459/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((139369/1000000),(136061/500000)), ((129531/1000000),(42911/125000)), ((324517/500000),(794813/1000000)), ((213541/500000),(592731/1000000)), ((655681/1000000),(796263/1000000)), ((72459/100000),(857343/1000000)), ((98723/250000),(110767/200000)), ((168267/500000),(545851/1000000)), ((107/250),(285327/500000)), ((758801/1000000),(855353/1000000)), ((444263/500000),1), ((69743/500000),(327749/1000000)), ((2887/20000),(152459/500000)), ((174663/200000),1)]
def cutGroup11 : List Cut := [⟨3,12,false,(152459/500000)⟩, ⟨4,4,true,(324517/500000)⟩, ⟨36,11,true,(69743/500000)⟩, ⟨5,1,false,(42911/125000)⟩, ⟨6,2,false,(794813/1000000)⟩, ⟨6,10,true,(444263/500000)⟩, ⟨6,11,false,(327749/1000000)⟩, ⟨37,4,true,(655681/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((139369/1000000),(136061/500000)), ((129531/1000000),(341359/1000000)), ((324517/500000),(794813/1000000)), ((213541/500000),(561383/1000000)), ((655681/1000000),(796263/1000000)), ((72459/100000),(426219/500000)), ((98723/250000),(110767/200000)), ((168267/500000),(517211/1000000)), ((107/250),(285327/500000)), ((758801/1000000),(426219/500000)), ((444263/500000),1), ((69743/500000),(327749/1000000)), ((8301/50000),(152459/500000)), ((112351/125000),1)]
def cutGroup12 : List Cut := [⟨8,12,true,(8301/50000)⟩, ⟨8,13,true,(436687/500000)⟩, ⟨38,3,false,(561383/1000000)⟩, ⟨12,5,false,(426219/500000)⟩, ⟨12,13,true,(112351/125000)⟩, ⟨13,7,false,(517211/1000000)⟩, ⟨44,1,false,(341359/1000000)⟩, ⟨39,9,false,(426219/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((139369/1000000),(136061/500000)), ((129531/1000000),(341359/1000000)), ((324517/500000),(794813/1000000)), ((213541/500000),(261783/500000)), ((341819/500000),(796263/1000000)), ((72459/100000),(426219/500000)), ((414243/1000000),(266159/500000)), ((5406/15625),(517211/1000000)), ((449591/1000000),(541461/1000000)), ((758801/1000000),(168279/200000)), ((444263/500000),1), ((69743/500000),(327749/1000000)), ((8301/50000),(152459/500000)), ((112351/125000),1)]
def cutGroup13 : List Cut := [⟨17,8,true,(449591/1000000)⟩, ⟨18,9,false,(168279/200000)⟩, ⟨22,4,true,(341819/500000)⟩, ⟨22,8,false,(541461/1000000)⟩, ⟨23,7,true,(5406/15625)⟩, ⟨24,6,true,(414243/1000000)⟩, ⟨25,6,false,(266159/500000)⟩, ⟨26,3,false,(261783/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((13979/100000),(136061/500000)), ((129531/1000000),(341359/1000000)), ((341819/500000),(794813/1000000)), ((213541/500000),(261783/500000)), ((341819/500000),(794813/1000000)), ((72459/100000),(426219/500000)), ((414243/1000000),(266159/500000)), ((5406/15625),(517211/1000000)), ((46467/100000),(541461/1000000)), ((797959/1000000),(168279/200000)), ((444263/500000),1), ((13979/100000),(327749/1000000)), ((8301/50000),(63363/250000)), ((112351/125000),(977807/1000000))]
def cutGroup14 : List Cut := [⟨26,8,true,(46467/100000)⟩, ⟨26,9,true,(797959/1000000)⟩, ⟨26,12,false,(63363/250000)⟩, ⟨26,13,false,(977807/1000000)⟩, ⟨41,2,true,(341819/500000)⟩, ⟨41,4,false,(794813/1000000)⟩, ⟨42,0,true,(13979/100000)⟩, ⟨43,11,true,(13979/100000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨27,2,false,(94709/125000)⟩, ⟨27,3,true,(433757/1000000)⟩, ⟨27,11,false,(229599/1000000)⟩, ⟨28,4,false,(94709/125000)⟩, ⟨29,5,false,(421407/500000)⟩, ⟨31,1,true,(26457/200000)⟩, ⟨32,1,false,(18093/62500)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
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
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  exact coordinate_bounds p hbox hs hstate96


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-81609751801/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-242964542373/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-97422470079/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-83243162501/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19748199147/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-15218094021/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-18364850403/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-45385914441/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-43503494929/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,4,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-30781088527/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-95277220821/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,6) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-69280170693/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,1,7) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-75752019111/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-84031002923/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-57923740183/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,7,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-73948507431/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-13468421997/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-142029564217/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-4801752281/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1160326641/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((-74280727/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (89885114603/250000000000)⟩, ⟨359, false, (147913/250000)⟩, ⟨135, false, (94709/125000)⟩, ⟨125, false, (42755001861/62500000000)⟩, ⟨59, false, (15379061007/31250000000)⟩, ⟨15, false, (4161418751/7812500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (29478637957/250000000000)⟩, ⟨145, true, (11732377007/31250000000)⟩, ⟨137, true, (17882250191/50000000000)⟩, ⟨135, true, (347/500)⟩, ⟨347, true, (287150843279/1000000000000)⟩, ⟨345, true, (30291/125000)⟩, ⟨124, true, (40024833531/62500000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (16792685051/31250000000)⟩, ⟨37, true, (242964542373/500000000000)⟩, ⟨35, true, (341819/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (89885114603/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((89885114603/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (147913/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((147913/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (94709/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((94709/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (42755001861/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((42755001861/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (15379061007/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((15379061007/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (4161418751/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4161418751/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (29478637957/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-29478637957/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (11732377007/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-11732377007/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,7) false (17882250191/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-17882250191/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (287150843279/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-287150843279/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30291/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30291/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (40024833531/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-40024833531/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (16792685051/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-16792685051/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (242964542373/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-242964542373/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (341819/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-341819/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,1,7,9⟩
def clause : Clause := [[(1,[15, 579]), (-1,[57, 159]), (-1,[59, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(-1,[345, 579]), (-1,[357, 459]), (1,[359, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(-1,[57, 179]), (1,[17, 579]), (-1,[79, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 18, 9], ⟨17, false, (173331/500000)⟩⟩, ⟨.polynomial 1, [5, 19, 8], ⟨79, false, (30613/100000)⟩⟩, ⟨.polynomial 2, [13, 12, 9], ⟨459, true, (151957/500000)⟩⟩, ⟨.polynomial 2, [3, 13, 10], ⟨457, false, (173541/1000000)⟩⟩, ⟨.polynomial 3, [25, 13, 22, 18, 9], ⟨357, true, (15033/62500)⟩⟩, ⟨.polynomial 4, [24, 14, 23, 17, 1], ⟨15, true, (489167/1000000)⟩⟩, ⟨.polynomial 5, [25, 13, 24, 3, 2], ⟨59, true, (225419/500000)⟩⟩, ⟨.polynomial 5, [11, 3, 25, 4, 26], ⟨579, false, (21267/200000)⟩⟩]
def state0 : List Endpoint := [⟨579, false, (21267/200000)⟩, ⟨59, true, (225419/500000)⟩, ⟨15, true, (489167/1000000)⟩, ⟨357, true, (15033/62500)⟩, ⟨457, false, (173541/1000000)⟩, ⟨459, true, (151957/500000)⟩, ⟨79, false, (30613/100000)⟩, ⟨17, false, (173331/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [26, 16, 1, 17, 13], ⟨579, true, (94951/1000000)⟩⟩, ⟨.polynomial 7, [11, 5, 25, 18, 4], ⟨145, false, (90593/200000)⟩⟩, ⟨.polynomial 8, [26, 1, 5, 7, 11], ⟨457, true, (162441/1000000)⟩⟩, ⟨.polynomial 8, [12, 7, 27, 2, 8], ⟨357, false, (32767/125000)⟩⟩, ⟨.polynomial 9, [1, 20, 9, 21, 4], ⟨145, true, (407871/1000000)⟩⟩, ⟨.polynomial 10, [35, 0, 7, 30, 16], ⟨14, true, (25669/50000)⟩⟩, ⟨.polynomial 11, [13, 4, 0, 23, 8], ⟨147, false, (55851/250000)⟩⟩, ⟨.polynomial 12, [35, 4, 33, 30, 3], ⟨47, true, (100749/250000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (100749/250000)⟩, ⟨147, false, (55851/250000)⟩, ⟨14, true, (25669/50000)⟩, ⟨145, true, (407871/1000000)⟩, ⟨357, false, (32767/125000)⟩, ⟨457, true, (162441/1000000)⟩, ⟨145, false, (90593/200000)⟩, ⟨579, true, (94951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [36, 25, 34, 29, 4], ⟨17, true, (299281/1000000)⟩⟩, ⟨.polynomial 14, [1, 23, 0, 27, 2], ⟨79, true, (73087/250000)⟩⟩, ⟨.polynomial 14, [16, 3, 2, 24, 28], ⟨17, false, (83097/250000)⟩⟩, ⟨.polynomial 15, [37, 25, 1, 28, 11], ⟨17, true, (337023/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (337023/1000000)⟩, ⟨17, false, (83097/250000)⟩, ⟨79, true, (73087/250000)⟩, ⟨17, true, (299281/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact false_of_endpoints (index := areaIndex (0,1,7))
    (l := 0) (u := 1) (low := (337023/1000000)) (high := (83097/250000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmp
