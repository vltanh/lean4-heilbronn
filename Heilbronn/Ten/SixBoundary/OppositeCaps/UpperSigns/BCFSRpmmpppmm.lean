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

/-! The scalar contradiction of the BC/FS route Rpmmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpppmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((10672107295711/15687500000000))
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

def seeds : List Endpoint := [⟨569, false, (133787997/251000000)⟩, ⟨469, false, (38094171673/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (34511302622267/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨245, true, (2111544013/12600200000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,6,9) false (38094171673/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((38094171673/63001000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252816474597/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252816474597/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2111544013/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2111544013/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [[(-1,[256, 279]), (1,[257, 269]), (-1,[259, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (-1,[267, 579]), (1,[279, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (-1,[269, 579]), (1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [[(-1,[46, 279]), (-1,[469, 27]), (1,[69, 247]), (-1,[49, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 5 1 7
def clause : Clause := [[(-1,[125, 367]), (-1,[157, 236]), (1,[127, 356]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(-1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,3,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 9 2 5 6 7
def clause : Clause := [[(-1,[256, 379]), (1,[567, 239]), (-1,[267, 359]), (-1,[257, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 9 2 5 1 7
def clause : Clause := [[(-1,[125, 379]), (-1,[157, 239]), (1,[127, 359]), (-1,[257, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(-1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 52, 22], ⟨47, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [7, 38, 23], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [7, 43, 23], ⟨127, false, (23021/50000)⟩⟩, ⟨.polynomial 3, [7, 45, 22], ⟨269, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [8, 41, 22], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 4, [9, 46, 23], ⟨279, false, (380989/1000000)⟩⟩, ⟨.polynomial 5, [70, 49, 67, 56, 21], ⟨123, true, (106463/1000000)⟩⟩, ⟨.polynomial 6, [69, 46, 68, 47, 12], ⟨29, true, (21741/200000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (21741/200000)⟩, ⟨123, true, (106463/1000000)⟩, ⟨279, false, (380989/1000000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨269, false, (380989/1000000)⟩, ⟨127, false, (23021/50000)⟩, ⟨247, false, (138099/200000)⟩, ⟨47, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [59, 48, 55, 54, 14], ⟨235, true, (126979/1000000)⟩⟩, ⟨.polynomial 8, [51, 46, 49, 47, 4], ⟨269, true, (129087/1000000)⟩⟩, ⟨.polynomial 9, [73, 33, 68, 54, 21], ⟨246, true, (26061/200000)⟩⟩, ⟨.polynomial 10, [2, 32, 52, 44, 16], ⟨357, true, (30849/125000)⟩⟩, ⟨.polynomial 11, [53, 32, 52, 33, 17], ⟨579, true, (21741/200000)⟩⟩, ⟨.polynomial 12, [6, 34, 56, 44, 16], ⟨127, true, (46441/200000)⟩⟩, ⟨.polynomial 13, [3, 30, 52, 37, 10], ⟨467, true, (99911/1000000)⟩⟩, ⟨.polynomial 14, [56, 31, 53, 2, 9], ⟨567, true, (94639/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (94639/1000000)⟩, ⟨467, true, (99911/1000000)⟩, ⟨127, true, (46441/200000)⟩, ⟨579, true, (21741/200000)⟩, ⟨357, true, (30849/125000)⟩, ⟨246, true, (26061/200000)⟩, ⟨269, true, (129087/1000000)⟩, ⟨235, true, (126979/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 39, 73, 6, 22], ⟨69, true, (34203/250000)⟩⟩, ⟨.polynomial 16, [9, 37, 70, 57, 27], ⟨129, true, (11311/100000)⟩⟩, ⟨.polynomial 17, [75, 34, 1, 40, 19], ⟨79, true, (127783/1000000)⟩⟩, ⟨.polynomial 18, [59, 35, 9, 6, 19], ⟨279, true, (147413/1000000)⟩⟩, ⟨.polynomial 19, [41, 84, 51, 82, 8, 81, 23], ⟨27, true, (62431/500000)⟩⟩, ⟨.polynomial 20, [50, 84, 59, 81, 70, 79, 20], ⟨236, true, (51427/500000)⟩⟩, ⟨.polynomial 21, [80, 2, 45, 1, 79, 60, 20], ⟨69, true, (81889/500000)⟩⟩, ⟨.polynomial 22, [66, 52, 44, 1, 64, 55, 20], ⟨356, true, (217311/1000000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (217311/1000000)⟩, ⟨69, true, (81889/500000)⟩, ⟨236, true, (51427/500000)⟩, ⟨27, true, (62431/500000)⟩, ⟨279, true, (147413/1000000)⟩, ⟨79, true, (127783/1000000)⟩, ⟨129, true, (11311/100000)⟩, ⟨69, true, (34203/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [80, 51, 45, 83, 78, 54, 26], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 24, [88, 41, 82, 63, 17, 10, 31], ⟨67, true, (4123/40000)⟩⟩, ⟨.polynomial 25, [69, 42, 46, 64, 8, 10, 30], ⟨167, true, (13927/125000)⟩⟩, ⟨.polynomial 26, [38, 8, 49], ⟨47, false, (618547/1000000)⟩⟩, ⟨.polynomial 27, [82, 3, 49], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 28, [7, 67, 58], ⟨237, true, (144427/500000)⟩⟩, ⟨.polynomial 29, [36, 10, 52], ⟨247, false, (318041/500000)⟩⟩, ⟨.polynomial 30, [73, 69, 15], ⟨257, true, (280639/1000000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (280639/1000000)⟩, ⟨247, false, (318041/500000)⟩, ⟨237, true, (144427/500000)⟩, ⟨15, true, (9043/31250)⟩, ⟨47, false, (618547/1000000)⟩, ⟨167, true, (13927/125000)⟩, ⟨67, true, (4123/40000)⟩, ⟨17, true, (6461/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨257, true, (280639/1000000)⟩, ⟨247, false, (318041/500000)⟩, ⟨237, true, (144427/500000)⟩, ⟨15, true, (9043/31250)⟩, ⟨47, false, (618547/1000000)⟩, ⟨167, true, (13927/125000)⟩, ⟨67, true, (4123/40000)⟩, ⟨356, true, (217311/1000000)⟩, ⟨69, true, (81889/500000)⟩, ⟨279, true, (147413/1000000)⟩, ⟨79, true, (127783/1000000)⟩, ⟨129, true, (11311/100000)⟩, ⟨567, true, (94639/1000000)⟩, ⟨467, true, (99911/1000000)⟩, ⟨127, true, (46441/200000)⟩, ⟨579, true, (21741/200000)⟩, ⟨29, true, (21741/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 17, 18, 19, 24, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 52, 53, 54, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 70, 72, 74, 75, 76, 77, 80, 85, 86, 87, 89, 90, 93, 94, 95, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [19, 9, 15], ⟨257, false, (496871/1000000)⟩⟩, ⟨.polynomial 32, [41, 40, 6], ⟨137, true, (37177/125000)⟩⟩, ⟨.polynomial 33, [15, 35, 31], ⟨469, true, (285911/1000000)⟩⟩, ⟨.polynomial 34, [35, 15, 8], ⟨156, true, (59811/200000)⟩⟩, ⟨.polynomial 35, [16, 19, 33], ⟨569, true, (37043/125000)⟩⟩, ⟨.polynomial 36, [7, 4], ⟨235, true, (148557/1000000)⟩⟩, ⟨.polynomial 37, [8, 7], ⟨234, true, (437/4000)⟩⟩, ⟨.polynomial 38, [10], ⟨13, true, (9043/31250)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (9043/31250)⟩, ⟨234, true, (437/4000)⟩, ⟨235, true, (148557/1000000)⟩, ⟨569, true, (37043/125000)⟩, ⟨156, true, (59811/200000)⟩, ⟨469, true, (285911/1000000)⟩, ⟨137, true, (37177/125000)⟩, ⟨257, false, (496871/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [49], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 22, 15, 65, 69, 2, 11], ⟨236, true, (25031/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [14, 23, 16, 66, 62, 44, 40], ⟨169, true, (24799/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [36, 8, 19, 67, 70, 60], ⟨246, true, (32907/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [13, 25, 57, 0, 28, 67, 22], ⟨69, true, (198227/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [33, 45, 27, 13, 73, 41, 40], ⟨37, false, (695189/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [34, 46, 28, 14, 38, 37], ⟨237, false, (63751/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [35, 47, 29, 15, 35], ⟨127, false, (458781/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (458781/1000000)⟩, ⟨237, false, (63751/100000)⟩, ⟨37, false, (695189/1000000)⟩, ⟨69, true, (198227/1000000)⟩, ⟨246, true, (32907/250000)⟩, ⟨169, true, (24799/200000)⟩, ⟨236, true, (25031/200000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [36, 48, 30, 16, 10, 57], ⟨357, true, (250569/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [37, 49, 31, 17, 63, 48], ⟨579, true, (108889/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [17, 30, 63, 65, 64, 27], ⟨269, true, (9843/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [38, 14, 0, 66, 38], ⟨569, false, (502501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [39, 2, 29, 20, 39], ⟨279, false, (363461/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [39, 17, 61, 28, 81, 79, 78], ⟨26, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [40, 54, 20, 5, 82, 80, 79], ⟨27, true, (78057/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [41, 55, 21, 6, 17, 43], ⟨257, false, (222937/500000)⟩⟩]
def state6 : List Endpoint := [⟨257, false, (222937/500000)⟩, ⟨27, true, (78057/500000)⟩, ⟨26, true, (22547/200000)⟩, ⟨279, false, (363461/1000000)⟩, ⟨569, false, (502501/1000000)⟩, ⟨269, true, (9843/62500)⟩, ⟨579, true, (108889/1000000)⟩, ⟨357, true, (250569/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 6, 61, 7, 16, 27, 76], ⟨17, true, (145651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [5, 54, 7, 37, 71, 6], ⟨279, true, (20321/125000)⟩⟩, ⟨.polynomial 40, [4, 80, 73], ⟨25, true, (59747/200000)⟩⟩, ⟨.polynomial 41, [52, 83, 14], ⟨469, false, (548103/1000000)⟩⟩, ⟨.polynomial 42, [81, 3, 60], ⟨15, true, (331651/1000000)⟩⟩, ⟨.polynomial 43, [19, 74, 68], ⟨237, true, (62231/200000)⟩⟩, ⟨.polynomial 44, [18, 75, 43], ⟨247, true, (324539/1000000)⟩⟩, ⟨.polynomial 1, [52, 5, 64], ⟨247, false, (620927/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (620927/1000000)⟩, ⟨247, true, (324539/1000000)⟩, ⟨237, true, (62231/200000)⟩, ⟨15, true, (331651/1000000)⟩, ⟨469, false, (548103/1000000)⟩, ⟨25, true, (59747/200000)⟩, ⟨279, true, (20321/125000)⟩, ⟨17, true, (145651/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [15, 69, 14], ⟨359, true, (226229/500000)⟩⟩, ⟨.polynomial 46, [73, 71, 22], ⟨139, true, (61999/200000)⟩⟩, ⟨.polynomial 6, [7, 45, 91, 80, 54], ⟨29, true, (118127/1000000)⟩⟩, ⟨.polynomial 8, [82, 9, 81, 80, 11], ⟨269, true, (89331/500000)⟩⟩, ⟨.polynomial 47, [96, 34, 28, 6, 22], ⟨123, true, (169307/1000000)⟩⟩, ⟨.polynomial 12, [0, 69, 85, 35, 55], ⟨127, true, (50691/200000)⟩⟩, ⟨.polynomial 48, [7, 67, 83, 71, 17], ⟨467, true, (106837/1000000)⟩⟩, ⟨.polynomial 49, [4, 73, 91, 88, 64], ⟨129, true, (116163/1000000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (116163/1000000)⟩, ⟨467, true, (106837/1000000)⟩, ⟨127, true, (50691/200000)⟩, ⟨123, true, (169307/1000000)⟩, ⟨269, true, (89331/500000)⟩, ⟨29, true, (118127/1000000)⟩, ⟨139, true, (61999/200000)⟩, ⟨359, true, (226229/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨129, true, (116163/1000000)⟩, ⟨467, true, (106837/1000000)⟩, ⟨127, true, (50691/200000)⟩, ⟨269, true, (89331/500000)⟩, ⟨29, true, (118127/1000000)⟩, ⟨139, true, (61999/200000)⟩, ⟨359, true, (226229/500000)⟩, ⟨247, false, (620927/1000000)⟩, ⟨237, true, (62231/200000)⟩, ⟨15, true, (331651/1000000)⟩, ⟨469, false, (548103/1000000)⟩, ⟨25, true, (59747/200000)⟩, ⟨257, false, (222937/500000)⟩, ⟨27, true, (78057/500000)⟩, ⟨569, false, (502501/1000000)⟩, ⟨579, true, (108889/1000000)⟩, ⟨127, false, (458781/1000000)⟩, ⟨237, false, (63751/100000)⟩, ⟨69, true, (198227/1000000)⟩, ⟨236, true, (25031/200000)⟩, ⟨345, false, (153/500)⟩, ⟨469, true, (285911/1000000)⟩, ⟨257, true, (280639/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 20, 22, 24, 25, 27, 30, 31, 37, 40, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 17, [60, 34, 18, 38, 10], ⟨79, true, (151389/1000000)⟩⟩, ⟨.polynomial 18, [52, 35, 4, 16, 15], ⟨279, true, (41789/250000)⟩⟩, ⟨.polynomial 21, [63, 0, 23, 15, 62, 52, 9], ⟨69, true, (6277/31250)⟩⟩, ⟨.polynomial 22, [56, 47, 40, 22, 25, 48, 19], ⟨356, true, (11147/50000)⟩⟩, ⟨.polynomial 50, [56, 46, 54, 10, 26, 47, 32], ⟨567, true, (102029/1000000)⟩⟩, ⟨.polynomial 25, [58, 39, 41, 55, 5, 0, 30], ⟨167, true, (5647/50000)⟩⟩, ⟨.polynomial 51, [25, 9, 49], ⟨239, true, (396817/1000000)⟩⟩, ⟨.polynomial 29, [34, 5, 45], ⟨247, false, (616339/1000000)⟩⟩]
def state9 : List Endpoint := [⟨247, false, (616339/1000000)⟩, ⟨239, true, (396817/1000000)⟩, ⟨167, true, (5647/50000)⟩, ⟨567, true, (102029/1000000)⟩, ⟨356, true, (11147/50000)⟩, ⟨69, true, (6277/31250)⟩, ⟨279, true, (41789/250000)⟩, ⟨79, true, (151389/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [60, 58, 3], ⟨257, true, (288029/1000000)⟩⟩, ⟨.polynomial 32, [54, 53, 3], ⟨137, true, (14947/50000)⟩⟩, ⟨.polynomial 33, [11, 48, 44], ⟨469, true, (292837/1000000)⟩⟩, ⟨.polynomial 34, [48, 6, 5], ⟨156, true, (307969/1000000)⟩⟩, ⟨.polynomial 35, [7, 27, 46], ⟨569, true, (151959/500000)⟩⟩, ⟨.polynomial 36, [21, 25], ⟨235, true, (87769/500000)⟩⟩, ⟨.polynomial 37, [22, 6], ⟨234, true, (123689/1000000)⟩⟩, ⟨.polynomial 38, [24], ⟨13, true, (331651/1000000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (331651/1000000)⟩, ⟨234, true, (123689/1000000)⟩, ⟨235, true, (87769/500000)⟩, ⟨569, true, (151959/500000)⟩, ⟨156, true, (307969/1000000)⟩, ⟨469, true, (292837/1000000)⟩, ⟨137, true, (14947/50000)⟩, ⟨257, true, (288029/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [47, 5, 13, 77, 80, 1, 9], ⟨236, true, (16751/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [48, 6, 14, 78, 80, 71], ⟨246, true, (66477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [35, 62, 68, 1, 18, 23, 53], ⟨169, true, (64017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [11, 20, 69, 1, 23, 79, 18], ⟨69, true, (53049/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [46, 57, 22, 11, 50, 49], ⟨237, false, (159171/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [47, 58, 23, 12, 47], ⟨127, false, (451391/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [48, 59, 24, 13, 8, 68], ⟨357, true, (51949/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [49, 60, 25, 14, 74, 59], ⟨579, true, (54857/500000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (54857/500000)⟩, ⟨357, true, (51949/200000)⟩, ⟨127, false, (451391/1000000)⟩, ⟨237, false, (159171/250000)⟩, ⟨69, true, (53049/250000)⟩, ⟨169, true, (64017/500000)⟩, ⟨246, true, (66477/500000)⟩, ⟨236, true, (16751/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [36, 19, 74, 76, 75, 22], ⟨269, true, (179619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [50, 12, 0, 77, 50], ⟨569, false, (48037/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [51, 2, 24, 17, 51], ⟨279, false, (177623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [51, 15, 72, 23, 91, 38, 89], ⟨26, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [52, 65, 18, 5, 14, 54], ⟨257, false, (441563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 5, 71, 6, 13, 38, 86], ⟨17, true, (157247/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 64, 6, 25, 81, 5], ⟨279, true, (87691/500000)⟩⟩, ⟨.polynomial 40, [3, 90, 83], ⟨25, true, (300829/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (300829/1000000)⟩, ⟨279, true, (87691/500000)⟩, ⟨17, true, (157247/1000000)⟩, ⟨257, false, (441563/1000000)⟩, ⟨26, true, (114829/1000000)⟩, ⟨279, false, (177623/500000)⟩, ⟨569, false, (48037/100000)⟩, ⟨269, true, (179619/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨25, true, (300829/1000000)⟩, ⟨279, true, (87691/500000)⟩, ⟨17, true, (157247/1000000)⟩, ⟨257, false, (441563/1000000)⟩, ⟨279, false, (177623/500000)⟩, ⟨569, false, (48037/100000)⟩, ⟨269, true, (179619/1000000)⟩, ⟨579, true, (54857/500000)⟩, ⟨357, true, (51949/200000)⟩, ⟨127, false, (451391/1000000)⟩, ⟨237, false, (159171/250000)⟩, ⟨69, true, (53049/250000)⟩, ⟨169, true, (64017/500000)⟩, ⟨246, true, (66477/500000)⟩, ⟨236, true, (16751/125000)⟩, ⟨13, true, (331651/1000000)⟩, ⟨137, true, (14947/50000)⟩, ⟨257, true, (288029/1000000)⟩, ⟨129, true, (116163/1000000)⟩, ⟨467, true, (106837/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 32, 33, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [29, 59, 11], ⟨469, false, (267067/500000)⟩⟩, ⟨.polynomial 42, [57, 3, 36], ⟨15, true, (343247/1000000)⟩⟩, ⟨.polynomial 43, [16, 50, 44], ⟨237, true, (40001/125000)⟩⟩, ⟨.polynomial 52, [17, 9, 44], ⟨239, true, (406627/1000000)⟩⟩, ⟨.polynomial 44, [17, 52, 23], ⟨247, true, (332791/1000000)⟩⟩, ⟨.polynomial 45, [13, 45, 12], ⟨359, true, (462459/1000000)⟩⟩, ⟨.polynomial 46, [49, 47, 18], ⟨139, true, (157017/500000)⟩⟩, ⟨.polynomial 6, [7, 25, 67, 56, 31], ⟨29, true, (23903/200000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (23903/200000)⟩, ⟨139, true, (157017/500000)⟩, ⟨359, true, (462459/1000000)⟩, ⟨247, true, (332791/1000000)⟩, ⟨239, true, (406627/1000000)⟩, ⟨237, true, (40001/125000)⟩, ⟨15, true, (343247/1000000)⟩, ⟨469, false, (267067/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [58, 9, 57, 56, 11], ⟨269, true, (36621/200000)⟩⟩, ⟨.polynomial 53, [71, 2, 24, 5, 39], ⟨123, true, (49547/250000)⟩⟩, ⟨.polynomial 12, [0, 45, 61, 26, 32], ⟨127, true, (128863/500000)⟩⟩, ⟨.polynomial 48, [6, 43, 59, 47, 15], ⟨467, true, (27867/250000)⟩⟩, ⟨.polynomial 49, [4, 49, 67, 64, 41], ⟨129, true, (7289/62500)⟩⟩, ⟨.polynomial 17, [71, 45, 24, 49, 12], ⟨79, true, (157781/1000000)⟩⟩, ⟨.polynomial 18, [63, 46, 5, 21, 19], ⟨279, true, (176179/1000000)⟩⟩, ⟨.polynomial 22, [66, 57, 50, 29, 32, 58, 24], ⟨356, true, (14371/62500)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (14371/62500)⟩, ⟨279, true, (176179/1000000)⟩, ⟨79, true, (157781/1000000)⟩, ⟨129, true, (7289/62500)⟩, ⟨467, true, (27867/250000)⟩, ⟨127, true, (128863/500000)⟩, ⟨123, true, (49547/250000)⟩, ⟨269, true, (36621/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [66, 56, 64, 10, 33, 57, 42], ⟨567, true, (104177/1000000)⟩⟩, ⟨.polynomial 25, [68, 49, 51, 65, 4, 0, 40], ⟨167, true, (22667/200000)⟩⟩, ⟨.polynomial 51, [32, 9, 59], ⟨239, true, (410113/1000000)⟩⟩, ⟨.polynomial 29, [44, 4, 55], ⟨247, false, (151829/250000)⟩⟩, ⟨.polynomial 30, [70, 68, 3], ⟨257, true, (290177/1000000)⟩⟩, ⟨.polynomial 32, [64, 63, 3], ⟨137, true, (59867/200000)⟩⟩, ⟨.polynomial 33, [10, 58, 54], ⟨469, true, (74367/250000)⟩⟩, ⟨.polynomial 34, [58, 6, 5], ⟨156, true, (19407/62500)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (19407/62500)⟩, ⟨469, true, (74367/250000)⟩, ⟨137, true, (59867/200000)⟩, ⟨257, true, (290177/1000000)⟩, ⟨247, false, (151829/250000)⟩, ⟨239, true, (410113/1000000)⟩, ⟨167, true, (22667/200000)⟩, ⟨567, true, (104177/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [7, 31, 56], ⟨569, true, (306891/1000000)⟩⟩, ⟨.polynomial 36, [22, 28], ⟨235, true, (181881/1000000)⟩⟩, ⟨.polynomial 37, [23, 6], ⟨234, true, (130031/1000000)⟩⟩, ⟨.polynomial 38, [25], ⟨13, true, (343247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [57, 5, 39, 87, 90, 1, 9], ⟨236, true, (137499/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [58, 6, 40, 88, 90, 81], ⟨246, true, (1673/12500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [40, 72, 78, 1, 17, 23, 63], ⟨169, true, (128737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [11, 19, 79, 1, 23, 89, 17], ⟨69, true, (2699/12500)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (2699/12500)⟩, ⟨169, true, (128737/1000000)⟩, ⟨246, true, (1673/12500)⟩, ⟨236, true, (137499/1000000)⟩, ⟨13, true, (343247/1000000)⟩, ⟨234, true, (130031/1000000)⟩, ⟨235, true, (181881/1000000)⟩, ⟨569, true, (306891/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨69, true, (2699/12500)⟩, ⟨169, true, (128737/1000000)⟩, ⟨246, true, (1673/12500)⟩, ⟨236, true, (137499/1000000)⟩, ⟨13, true, (343247/1000000)⟩, ⟨235, true, (181881/1000000)⟩, ⟨569, true, (306891/1000000)⟩, ⟨156, true, (19407/62500)⟩, ⟨137, true, (59867/200000)⟩, ⟨257, true, (290177/1000000)⟩, ⟨567, true, (104177/1000000)⟩, ⟨356, true, (14371/62500)⟩, ⟨279, true, (176179/1000000)⟩, ⟨129, true, (7289/62500)⟩, ⟨467, true, (27867/250000)⟩, ⟨127, true, (128863/500000)⟩, ⟨15, true, (343247/1000000)⟩, ⟨25, true, (300829/1000000)⟩, ⟨257, false, (441563/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 15, 16, 17, 19, 20, 21, 30, 32, 35, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [23, 33, 15, 9, 26, 25], ⟨237, false, (159111/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [24, 34, 16, 10, 24], ⟨127, false, (449243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [25, 35, 17, 11, 7, 44], ⟨357, true, (65561/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [26, 36, 18, 12, 50, 35], ⟨579, true, (54977/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [22, 14, 50, 52, 51, 16], ⟨269, true, (183273/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [27, 11, 0, 53, 27], ⟨569, false, (119179/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [28, 2, 18, 15, 28], ⟨279, false, (176429/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [28, 14, 48, 18, 67, 24, 65], ⟨26, true, (115051/1000000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (115051/1000000)⟩, ⟨279, false, (176429/500000)⟩, ⟨569, false, (119179/250000)⟩, ⟨269, true, (183273/1000000)⟩, ⟨579, true, (54977/500000)⟩, ⟨357, true, (65561/250000)⟩, ⟨127, false, (449243/1000000)⟩, ⟨237, false, (159111/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [29, 41, 16, 5, 13, 31], ⟨257, false, (88103/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [29, 5, 47, 6, 13, 25, 62], ⟨17, true, (160449/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 40, 6, 20, 57, 5], ⟨279, true, (8883/50000)⟩⟩, ⟨.polynomial 40, [3, 66, 59], ⟨25, true, (301051/1000000)⟩⟩, ⟨.polynomial 41, [39, 69, 12], ⟨469, false, (53041/100000)⟩⟩, ⟨.polynomial 42, [67, 3, 46], ⟨15, true, (346449/1000000)⟩⟩, ⟨.polynomial 43, [17, 60, 54], ⟨237, true, (323499/1000000)⟩⟩, ⟨.polynomial 52, [18, 10, 54], ⟨239, true, (103443/250000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (103443/250000)⟩, ⟨237, true, (323499/1000000)⟩, ⟨15, true, (346449/1000000)⟩, ⟨469, false, (53041/100000)⟩, ⟨25, true, (301051/1000000)⟩, ⟨279, true, (8883/50000)⟩, ⟨17, true, (160449/1000000)⟩, ⟨257, false, (88103/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [18, 62, 30], ⟨247, true, (84577/250000)⟩⟩, ⟨.polynomial 46, [58, 56, 18], ⟨139, true, (314737/1000000)⟩⟩, ⟨.polynomial 6, [6, 31, 76, 65, 41], ⟨29, true, (119713/1000000)⟩⟩, ⟨.polynomial 8, [67, 8, 66, 65, 10], ⟨269, true, (184021/1000000)⟩⟩, ⟨.polynomial 53, [80, 2, 24, 4, 48], ⟨123, true, (8277/40000)⟩⟩, ⟨.polynomial 12, [0, 54, 70, 29, 42], ⟨127, true, (129483/500000)⟩⟩, ⟨.polynomial 48, [5, 52, 68, 56, 15], ⟨467, true, (28419/250000)⟩⟩, ⟨.polynomial 14, [32, 53, 69, 19, 16], ⟨567, true, (105459/1000000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (105459/1000000)⟩, ⟨467, true, (28419/250000)⟩, ⟨127, true, (129483/500000)⟩, ⟨123, true, (8277/40000)⟩, ⟨269, true, (184021/1000000)⟩, ⟨29, true, (119713/1000000)⟩, ⟨139, true, (314737/1000000)⟩, ⟨247, true, (84577/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [5, 59, 77, 74, 51], ⟨129, true, (11669/100000)⟩⟩, ⟨.polynomial 17, [81, 55, 25, 59, 12], ⟨79, true, (159541/1000000)⟩⟩, ⟨.polynomial 18, [73, 56, 6, 22, 20], ⟨279, true, (177833/1000000)⟩⟩, ⟨.polynomial 22, [76, 67, 60, 30, 36, 68, 25], ⟨356, true, (232203/1000000)⟩⟩, ⟨.polynomial 25, [77, 58, 60, 74, 3, 4, 50], ⟨167, true, (113543/1000000)⟩⟩, ⟨.polynomial 51, [32, 9, 68], ⟨239, true, (10363/25000)⟩⟩, ⟨.polynomial 29, [54, 3, 64], ⟨247, false, (302831/500000)⟩⟩, ⟨.polynomial 30, [79, 77, 7], ⟨257, true, (291459/1000000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (291459/1000000)⟩, ⟨247, false, (302831/500000)⟩, ⟨239, true, (10363/25000)⟩, ⟨167, true, (113543/1000000)⟩, ⟨356, true, (232203/1000000)⟩, ⟨279, true, (177833/1000000)⟩, ⟨79, true, (159541/1000000)⟩, ⟨129, true, (11669/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [73, 72, 3], ⟨137, true, (299543/1000000)⟩⟩, ⟨.polynomial 33, [10, 67, 63], ⟨469, true, (74919/250000)⟩⟩, ⟨.polynomial 34, [67, 10, 5], ⟨156, true, (156001/500000)⟩⟩, ⟨.polynomial 35, [11, 31, 65], ⟨569, true, (308413/1000000)⟩⟩, ⟨.polynomial 36, [21, 27], ⟨235, true, (46049/250000)⟩⟩, ⟨.polynomial 37, [22, 6], ⟨234, true, (131973/1000000)⟩⟩, ⟨.polynomial 38, [24], ⟨13, true, (346449/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [66, 5, 39, 96, 99, 1, 9], ⟨236, true, (138651/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (138651/1000000)⟩, ⟨13, true, (346449/1000000)⟩, ⟨234, true, (131973/1000000)⟩, ⟨235, true, (46049/250000)⟩, ⟨569, true, (308413/1000000)⟩, ⟨156, true, (156001/500000)⟩, ⟨469, true, (74919/250000)⟩, ⟨137, true, (299543/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (138651/1000000)⟩, ⟨13, true, (346449/1000000)⟩, ⟨235, true, (46049/250000)⟩, ⟨569, true, (308413/1000000)⟩, ⟨156, true, (156001/500000)⟩, ⟨469, true, (74919/250000)⟩, ⟨137, true, (299543/1000000)⟩, ⟨257, true, (291459/1000000)⟩, ⟨247, false, (302831/500000)⟩, ⟨356, true, (232203/1000000)⟩, ⟨279, true, (177833/1000000)⟩, ⟨79, true, (159541/1000000)⟩, ⟨129, true, (11669/100000)⟩, ⟨567, true, (105459/1000000)⟩, ⟨467, true, (28419/250000)⟩, ⟨127, true, (129483/500000)⟩, ⟨29, true, (119713/1000000)⟩, ⟨139, true, (314737/1000000)⟩, ⟨15, true, (346449/1000000)⟩, ⟨25, true, (301051/1000000)⟩, ⟨257, false, (88103/200000)⟩, ⟨237, false, (159111/250000)⟩, ⟨69, true, (2699/12500)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21, 22, 26, 28, 31, 39, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [31, 5, 22, 61, 63, 54], ⟨246, true, (134263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [22, 45, 51, 1, 13, 18, 36], ⟨169, true, (64431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [10, 16, 52, 1, 18, 62, 13], ⟨69, true, (54181/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [30, 40, 18, 10, 33, 32], ⟨237, false, (636301/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [31, 41, 19, 11, 31], ⟨127, false, (447961/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [32, 42, 20, 12, 7, 51], ⟨357, true, (65893/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [33, 43, 21, 13, 57, 42], ⟨579, true, (110097/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [27, 20, 57, 59, 58, 17], ⟨269, true, (92029/500000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (92029/500000)⟩, ⟨579, true, (110097/1000000)⟩, ⟨357, true, (65893/250000)⟩, ⟨127, false, (447961/1000000)⟩, ⟨237, false, (636301/1000000)⟩, ⟨69, true, (54181/250000)⟩, ⟨169, true, (64431/500000)⟩, ⟨246, true, (134263/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [34, 11, 0, 60, 34], ⟨569, false, (475931/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [35, 2, 19, 16, 35], ⟨279, false, (351433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 14, 55, 19, 74, 29, 72], ⟨26, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [36, 48, 17, 5, 13, 38], ⟨257, false, (55009/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 5, 54, 6, 13, 30, 69], ⟨17, true, (2017/12500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 47, 6, 26, 64, 5], ⟨279, true, (17819/100000)⟩⟩, ⟨.polynomial 40, [3, 73, 66], ⟨25, true, (12043/40000)⟩⟩, ⟨.polynomial 41, [46, 76, 12], ⟨469, false, (264803/500000)⟩⟩]
def state23 : List Endpoint := [⟨469, false, (264803/500000)⟩, ⟨25, true, (12043/40000)⟩, ⟨279, true, (17819/100000)⟩, ⟨17, true, (2017/12500)⟩, ⟨257, false, (55009/125000)⟩, ⟨26, true, (4603/40000)⟩, ⟨279, false, (351433/1000000)⟩, ⟨569, false, (475931/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [74, 3, 53], ⟨15, true, (2171/6250)⟩⟩, ⟨.polynomial 43, [17, 67, 61], ⟨237, true, (324651/1000000)⟩⟩, ⟨.polynomial 52, [18, 10, 61], ⟨239, true, (415709/1000000)⟩⟩, ⟨.polynomial 44, [18, 69, 33], ⟨247, true, (340939/1000000)⟩⟩, ⟨.polynomial 46, [65, 63, 18], ⟨139, true, (157431/500000)⟩⟩, ⟨.polynomial 6, [6, 33, 83, 72, 48], ⟨29, true, (5987/50000)⟩⟩, ⟨.polynomial 8, [74, 8, 73, 72, 10], ⟨269, true, (184319/1000000)⟩⟩, ⟨.polynomial 53, [87, 2, 24, 4, 55], ⟨123, true, (209351/1000000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (209351/1000000)⟩, ⟨269, true, (184319/1000000)⟩, ⟨29, true, (5987/50000)⟩, ⟨139, true, (157431/500000)⟩, ⟨247, true, (340939/1000000)⟩, ⟨239, true, (415709/1000000)⟩, ⟨237, true, (324651/1000000)⟩, ⟨15, true, (2171/6250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [0, 61, 77, 30, 49], ⟨127, true, (64847/250000)⟩⟩, ⟨.polynomial 48, [5, 59, 75, 63, 15], ⟨467, true, (114833/1000000)⟩⟩, ⟨.polynomial 14, [33, 60, 76, 19, 16], ⟨567, true, (13283/125000)⟩⟩, ⟨.polynomial 49, [5, 66, 84, 81, 58], ⟨129, true, (116699/1000000)⟩⟩, ⟨.polynomial 17, [88, 62, 25, 66, 12], ⟨79, true, (6397/40000)⟩⟩, ⟨.polynomial 18, [80, 63, 6, 22, 20], ⟨279, true, (713/4000)⟩⟩, ⟨.polynomial 22, [83, 74, 67, 30, 37, 75, 25], ⟨356, true, (233373/1000000)⟩⟩, ⟨.polynomial 25, [84, 65, 67, 81, 3, 4, 57], ⟨167, true, (113669/1000000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (113669/1000000)⟩, ⟨356, true, (233373/1000000)⟩, ⟨279, true, (713/4000)⟩, ⟨79, true, (6397/40000)⟩, ⟨129, true, (116699/1000000)⟩, ⟨567, true, (13283/125000)⟩, ⟨467, true, (114833/1000000)⟩, ⟨127, true, (64847/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (113669/1000000)⟩, ⟨356, true, (233373/1000000)⟩, ⟨279, true, (713/4000)⟩, ⟨79, true, (6397/40000)⟩, ⟨129, true, (116699/1000000)⟩, ⟨567, true, (13283/125000)⟩, ⟨467, true, (114833/1000000)⟩, ⟨127, true, (64847/250000)⟩, ⟨269, true, (184319/1000000)⟩, ⟨29, true, (5987/50000)⟩, ⟨139, true, (157431/500000)⟩, ⟨237, true, (324651/1000000)⟩, ⟨15, true, (2171/6250)⟩, ⟨25, true, (12043/40000)⟩, ⟨257, false, (55009/125000)⟩, ⟨579, true, (110097/1000000)⟩, ⟨237, false, (636301/1000000)⟩, ⟨69, true, (54181/250000)⟩, ⟨236, true, (138651/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 17, 20, 25, 28, 29, 32, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [18, 8, 39], ⟨239, true, (41597/100000)⟩⟩, ⟨.polynomial 29, [25, 3, 35], ⟨247, false, (121049/200000)⟩⟩, ⟨.polynomial 30, [50, 48, 7], ⟨257, true, (36533/125000)⟩⟩, ⟨.polynomial 32, [44, 43, 3], ⟨137, true, (299669/1000000)⟩⟩, ⟨.polynomial 33, [10, 38, 34], ⟨469, true, (300833/1000000)⟩⟩, ⟨.polynomial 34, [38, 10, 5], ⟨156, true, (312933/1000000)⟩⟩, ⟨.polynomial 35, [11, 21, 36], ⟨569, true, (309361/1000000)⟩⟩, ⟨.polynomial 36, [18, 21], ⟨235, true, (184993/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (184993/1000000)⟩, ⟨569, true, (309361/1000000)⟩, ⟨156, true, (312933/1000000)⟩, ⟨469, true, (300833/1000000)⟩, ⟨137, true, (299669/1000000)⟩, ⟨257, true, (36533/125000)⟩, ⟨247, false, (121049/200000)⟩, ⟨239, true, (41597/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [19, 6], ⟨234, true, (5303/40000)⟩⟩, ⟨.polynomial 38, [21], ⟨13, true, (2171/6250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [37, 5, 27, 67, 70, 1, 9], ⟨236, true, (34751/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [38, 6, 28, 68, 70, 61], ⟨246, true, (33621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [28, 52, 58, 1, 16, 22, 43], ⟨169, true, (12889/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [11, 19, 59, 1, 22, 69, 16], ⟨69, true, (216907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [37, 47, 21, 11, 40, 39], ⟨237, false, (636211/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [38, 48, 22, 12, 7, 57], ⟨357, true, (66083/250000)⟩⟩]
def state27 : List Endpoint := [⟨357, true, (66083/250000)⟩, ⟨237, false, (636211/1000000)⟩, ⟨69, true, (216907/1000000)⟩, ⟨169, true, (12889/100000)⟩, ⟨246, true, (33621/250000)⟩, ⟨236, true, (34751/250000)⟩, ⟨13, true, (2171/6250)⟩, ⟨234, true, (5303/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [39, 49, 23, 13, 63, 48], ⟨579, true, (110187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [31, 22, 63, 65, 64, 19], ⟨269, true, (184331/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [40, 11, 0, 66, 40], ⟨569, false, (237829/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [41, 2, 21, 16, 41], ⟨279, false, (175269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [41, 14, 61, 21, 80, 33, 78], ⟨26, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [42, 54, 17, 5, 13, 44], ⟨257, false, (109967/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 5, 60, 6, 12, 34, 75], ⟨17, true, (40409/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 53, 6, 28, 70, 5], ⟨279, true, (17839/100000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (17839/100000)⟩, ⟨17, true, (40409/250000)⟩, ⟨257, false, (109967/250000)⟩, ⟨26, true, (115077/1000000)⟩, ⟨279, false, (175269/500000)⟩, ⟨569, false, (237829/500000)⟩, ⟨269, true, (184331/1000000)⟩, ⟨579, true, (110187/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [3, 79, 72], ⟨25, true, (301077/1000000)⟩⟩, ⟨.polynomial 41, [52, 82, 11], ⟨469, false, (529423/1000000)⟩⟩, ⟨.polynomial 42, [80, 3, 59], ⟨15, true, (86909/250000)⟩⟩, ⟨.polynomial 43, [16, 73, 67], ⟨237, true, (81251/250000)⟩⟩, ⟨.polynomial 52, [17, 10, 67], ⟨239, true, (83267/200000)⟩⟩, ⟨.polynomial 44, [17, 75, 35], ⟨247, true, (342317/1000000)⟩⟩, ⟨.polynomial 46, [71, 69, 17], ⟨139, true, (31489/100000)⟩⟩, ⟨.polynomial 6, [6, 35, 89, 78, 54], ⟨29, true, (1871/15625)⟩⟩]
def state29 : List Endpoint := [⟨29, true, (1871/15625)⟩, ⟨139, true, (31489/100000)⟩, ⟨247, true, (342317/1000000)⟩, ⟨239, true, (83267/200000)⟩, ⟨237, true, (81251/250000)⟩, ⟨15, true, (86909/250000)⟩, ⟨469, false, (529423/1000000)⟩, ⟨25, true, (301077/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨29, true, (1871/15625)⟩, ⟨139, true, (31489/100000)⟩, ⟨247, true, (342317/1000000)⟩, ⟨239, true, (83267/200000)⟩, ⟨237, true, (81251/250000)⟩, ⟨15, true, (86909/250000)⟩, ⟨469, false, (529423/1000000)⟩, ⟨279, true, (17839/100000)⟩, ⟨257, false, (109967/250000)⟩, ⟨279, false, (175269/500000)⟩, ⟨569, false, (237829/500000)⟩, ⟨579, true, (110187/1000000)⟩, ⟨237, false, (636211/1000000)⟩, ⟨69, true, (216907/1000000)⟩, ⟨236, true, (34751/250000)⟩, ⟨13, true, (2171/6250)⟩, ⟨137, true, (299669/1000000)⟩, ⟨257, true, (36533/125000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 15, 17, 18, 21, 22, 28, 29, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [47, 7, 46, 45, 8], ⟨269, true, (92223/500000)⟩⟩, ⟨.polynomial 53, [60, 2, 16, 4, 28], ⟨123, true, (105037/500000)⟩⟩, ⟨.polynomial 12, [0, 34, 50, 18, 22], ⟨127, true, (64891/250000)⟩⟩, ⟨.polynomial 48, [5, 32, 48, 36, 12], ⟨467, true, (28873/250000)⟩⟩, ⟨.polynomial 14, [21, 33, 49, 15, 13], ⟨567, true, (26693/250000)⟩⟩, ⟨.polynomial 49, [5, 39, 57, 54, 31], ⟨129, true, (1167/10000)⟩⟩, ⟨.polynomial 17, [61, 35, 19, 39, 12], ⟨79, true, (40003/250000)⟩⟩, ⟨.polynomial 18, [53, 36, 6, 18, 17], ⟨279, true, (178417/1000000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (178417/1000000)⟩, ⟨79, true, (40003/250000)⟩, ⟨129, true, (1167/10000)⟩, ⟨567, true, (26693/250000)⟩, ⟨467, true, (28873/250000)⟩, ⟨127, true, (64891/250000)⟩, ⟨123, true, (105037/500000)⟩, ⟨269, true, (92223/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [56, 37, 39, 53, 2, 3, 29], ⟨167, true, (28437/250000)⟩⟩, ⟨.polynomial 51, [23, 8, 47], ⟨239, true, (8329/20000)⟩⟩, ⟨.polynomial 29, [33, 2, 43], ⟨247, false, (302539/500000)⟩⟩, ⟨.polynomial 30, [58, 56, 6], ⟨257, true, (73193/250000)⟩⟩, ⟨.polynomial 32, [52, 51, 3], ⟨137, true, (74937/250000)⟩⟩, ⟨.polynomial 33, [9, 46, 42], ⟨469, true, (75373/250000)⟩⟩, ⟨.polynomial 35, [9, 25, 43], ⟨569, true, (309959/1000000)⟩⟩, ⟨.polynomial 36, [19, 23], ⟨235, true, (185259/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (185259/1000000)⟩, ⟨569, true, (309959/1000000)⟩, ⟨469, true, (75373/250000)⟩, ⟨137, true, (74937/250000)⟩, ⟨257, true, (73193/250000)⟩, ⟨247, false, (302539/500000)⟩, ⟨239, true, (8329/20000)⟩, ⟨167, true, (28437/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 37, [20, 5], ⟨234, true, (33193/250000)⟩⟩, ⟨.polynomial 38, [22], ⟨13, true, (86909/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [44, 4, 31, 74, 77, 1, 8], ⟨236, true, (139117/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [45, 5, 32, 75, 77, 68], ⟨246, true, (13461/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [32, 59, 65, 1, 14, 21, 50], ⟨169, true, (128899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [10, 17, 66, 1, 21, 76, 14], ⟨69, true, (54241/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [44, 54, 19, 10, 47, 46], ⟨237, false, (318077/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [45, 55, 20, 11, 7, 64], ⟨357, true, (52957/200000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (52957/200000)⟩, ⟨237, false, (318077/500000)⟩, ⟨69, true, (54241/250000)⟩, ⟨169, true, (128899/1000000)⟩, ⟨246, true, (13461/100000)⟩, ⟨236, true, (139117/1000000)⟩, ⟨13, true, (86909/250000)⟩, ⟨234, true, (33193/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [46, 56, 21, 12, 70, 55], ⟨579, true, (27561/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [33, 20, 70, 72, 71, 17], ⟨269, true, (46113/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [47, 11, 0, 73, 47], ⟨569, false, (475537/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [48, 2, 19, 15, 48], ⟨279, false, (349973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [48, 60, 15, 4, 12, 50], ⟨257, false, (87953/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 4, 66, 5, 11, 34, 81], ⟨17, true, (16173/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 59, 5, 25, 76, 4], ⟨279, true, (89243/500000)⟩⟩, ⟨.polynomial 41, [57, 87, 9], ⟨469, false, (264683/500000)⟩⟩]
def state33 : List Endpoint := [⟨469, false, (264683/500000)⟩, ⟨279, true, (89243/500000)⟩, ⟨17, true, (16173/100000)⟩, ⟨257, false, (87953/200000)⟩, ⟨279, false, (349973/1000000)⟩, ⟨569, false, (475537/1000000)⟩, ⟨269, true, (46113/250000)⟩, ⟨579, true, (27561/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [85, 2, 64], ⟨15, true, (34773/100000)⟩⟩, ⟨.polynomial 43, [14, 78, 72], ⟨237, true, (325117/1000000)⟩⟩, ⟨.polynomial 52, [15, 8, 72], ⟨239, true, (416569/1000000)⟩⟩, ⟨.polynomial 44, [15, 80, 31], ⟨247, true, (171551/500000)⟩⟩, ⟨.polynomial 46, [76, 74, 15], ⟨139, true, (314899/1000000)⟩⟩, ⟨.polynomial 8, [84, 6, 83, 82, 8], ⟨269, true, (18451/100000)⟩⟩, ⟨.polynomial 53, [97, 1, 20, 3, 65], ⟨123, true, (26289/125000)⟩⟩, ⟨.polynomial 12, [0, 71, 87, 26, 59], ⟨127, true, (64913/250000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (64913/250000)⟩, ⟨123, true, (26289/125000)⟩, ⟨269, true, (18451/100000)⟩, ⟨139, true, (314899/1000000)⟩, ⟨247, true, (171551/500000)⟩, ⟨239, true, (416569/1000000)⟩, ⟨237, true, (325117/1000000)⟩, ⟨15, true, (34773/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨127, true, (64913/250000)⟩, ⟨269, true, (18451/100000)⟩, ⟨139, true, (314899/1000000)⟩, ⟨247, true, (171551/500000)⟩, ⟨237, true, (325117/1000000)⟩, ⟨15, true, (34773/100000)⟩, ⟨469, false, (264683/500000)⟩, ⟨257, false, (87953/200000)⟩, ⟨279, false, (349973/1000000)⟩, ⟨569, false, (475537/1000000)⟩, ⟨579, true, (27561/250000)⟩, ⟨237, false, (318077/500000)⟩, ⟨69, true, (54241/250000)⟩, ⟨236, true, (139117/1000000)⟩, ⟨257, true, (73193/250000)⟩, ⟨129, true, (1167/10000)⟩, ⟨29, true, (1871/15625)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 2, 3, 4, 6, 7, 8, 11, 12, 13, 15, 17, 18, 21, 28, 34, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [3, 28, 44, 32, 8], ⟨467, true, (115887/1000000)⟩⟩, ⟨.polynomial 14, [15, 29, 45, 11, 9], ⟨567, true, (21419/200000)⟩⟩, ⟨.polynomial 17, [56, 30, 14, 34, 8], ⟨79, true, (160039/1000000)⟩⟩, ⟨.polynomial 18, [48, 31, 4, 13, 12], ⟨279, true, (178499/1000000)⟩⟩, ⟨.polynomial 25, [51, 32, 34, 48, 19, 2, 24], ⟨167, true, (56899/500000)⟩⟩, ⟨.polynomial 51, [18, 6, 42], ⟨239, true, (416627/1000000)⟩⟩, ⟨.polynomial 29, [28, 2, 38], ⟨247, false, (151249/250000)⟩⟩, ⟨.polynomial 30, [53, 51, 5], ⟨257, true, (58619/200000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (58619/200000)⟩, ⟨247, false, (151249/250000)⟩, ⟨239, true, (416627/1000000)⟩, ⟨167, true, (56899/500000)⟩, ⟨279, true, (178499/1000000)⟩, ⟨79, true, (160039/1000000)⟩, ⟨567, true, (21419/200000)⟩, ⟨467, true, (115887/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [47, 46, 3], ⟨137, true, (149899/500000)⟩⟩, ⟨.polynomial 33, [8, 41, 37], ⟨469, true, (301887/1000000)⟩⟩, ⟨.polynomial 35, [8, 20, 38], ⟨569, true, (310339/1000000)⟩⟩, ⟨.polynomial 36, [15, 18], ⟨235, true, (46339/250000)⟩⟩, ⟨.polynomial 37, [16, 5], ⟨234, true, (33211/250000)⟩⟩, ⟨.polynomial 38, [18], ⟨13, true, (34773/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [39, 4, 26, 69, 72, 1, 8], ⟨236, true, (69579/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [40, 5, 27, 70, 72, 63], ⟨246, true, (67343/500000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (67343/500000)⟩, ⟨236, true, (69579/500000)⟩, ⟨13, true, (34773/100000)⟩, ⟨234, true, (33211/250000)⟩, ⟨235, true, (46339/250000)⟩, ⟨569, true, (310339/1000000)⟩, ⟨469, true, (301887/1000000)⟩, ⟨137, true, (149899/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [27, 54, 60, 1, 31, 18, 45], ⟨169, true, (16113/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [10, 16, 61, 1, 33, 71, 14], ⟨69, true, (216989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [39, 49, 18, 10, 42, 41], ⟨237, false, (318059/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [40, 50, 19, 11, 40], ⟨127, false, (17853/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [41, 51, 20, 12, 8, 60], ⟨357, true, (53013/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [42, 52, 21, 13, 66, 51], ⟨579, true, (2757/25000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [29, 20, 66, 68, 67, 18], ⟨269, true, (184513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [43, 12, 0, 69, 43], ⟨569, false, (118869/250000)⟩⟩]
def state37 : List Endpoint := [⟨569, false, (118869/250000)⟩, ⟨269, true, (184513/1000000)⟩, ⟨579, true, (2757/25000)⟩, ⟨357, true, (53013/200000)⟩, ⟨127, false, (17853/40000)⟩, ⟨237, false, (318059/500000)⟩, ⟨69, true, (216989/1000000)⟩, ⟨169, true, (16113/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [44, 2, 20, 16, 44], ⟨279, false, (174807/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [44, 56, 16, 4, 13, 46], ⟨257, false, (439707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 4, 62, 5, 12, 31, 77], ⟨17, true, (20221/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 55, 5, 25, 72, 4], ⟨279, true, (178537/1000000)⟩⟩, ⟨.polynomial 41, [53, 83, 10], ⟨469, false, (529341/1000000)⟩⟩, ⟨.polynomial 42, [81, 2, 60], ⟨15, true, (43471/125000)⟩⟩, ⟨.polynomial 43, [15, 74, 68], ⟨237, true, (162579/500000)⟩⟩, ⟨.polynomial 52, [16, 8, 68], ⟨239, true, (416671/1000000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (416671/1000000)⟩, ⟨237, true, (162579/500000)⟩, ⟨15, true, (43471/125000)⟩, ⟨469, false, (529341/1000000)⟩, ⟨279, true, (178537/1000000)⟩, ⟨17, true, (20221/125000)⟩, ⟨257, false, (439707/1000000)⟩, ⟨279, false, (174807/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [16, 76, 31], ⟨247, true, (343573/1000000)⟩⟩, ⟨.polynomial 46, [72, 70, 16], ⟨139, true, (39363/125000)⟩⟩, ⟨.polynomial 8, [80, 6, 79, 78, 8], ⟨269, true, (36909/200000)⟩⟩, ⟨.polynomial 54, [2, 66, 27, 69, 15], ⟨457, true, (132661/1000000)⟩⟩, ⟨.polynomial 48, [3, 64, 80, 68, 11], ⟨467, true, (116131/1000000)⟩⟩, ⟨.polynomial 14, [29, 65, 81, 15, 12], ⟨567, true, (1073/10000)⟩⟩, ⟨.polynomial 17, [92, 66, 20, 70, 9], ⟨79, true, (160051/1000000)⟩⟩, ⟨.polynomial 18, [84, 67, 4, 17, 15], ⟨279, true, (11159/62500)⟩⟩]
def state39 : List Endpoint := [⟨279, true, (11159/62500)⟩, ⟨79, true, (160051/1000000)⟩, ⟨567, true, (1073/10000)⟩, ⟨467, true, (116131/1000000)⟩, ⟨457, true, (132661/1000000)⟩, ⟨269, true, (36909/200000)⟩, ⟨139, true, (39363/125000)⟩, ⟨247, true, (343573/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨279, true, (11159/62500)⟩, ⟨79, true, (160051/1000000)⟩, ⟨567, true, (1073/10000)⟩, ⟨467, true, (116131/1000000)⟩, ⟨457, true, (132661/1000000)⟩, ⟨269, true, (36909/200000)⟩, ⟨139, true, (39363/125000)⟩, ⟨239, true, (416671/1000000)⟩, ⟨237, true, (162579/500000)⟩, ⟨15, true, (43471/125000)⟩, ⟨257, false, (439707/1000000)⟩, ⟨579, true, (2757/25000)⟩, ⟨237, false, (318059/500000)⟩, ⟨69, true, (216989/1000000)⟩, ⟨236, true, (69579/500000)⟩, ⟨257, true, (58619/200000)⟩, ⟨129, true, (1167/10000)⟩, ⟨29, true, (1871/15625)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 18, 21, 22, 25, 32, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [48, 37, 32, 7, 15, 6, 19], ⟨127, true, (1039/4000)⟩⟩, ⟨.polynomial 25, [49, 30, 32, 46, 17, 3, 22], ⟨167, true, (11383/100000)⟩⟩, ⟨.polynomial 51, [16, 7, 40], ⟨239, true, (416703/1000000)⟩⟩, ⟨.polynomial 29, [26, 3, 36], ⟨247, false, (604951/1000000)⟩⟩, ⟨.polynomial 30, [51, 49, 6], ⟨257, true, (2933/10000)⟩⟩, ⟨.polynomial 32, [45, 44, 3], ⟨137, true, (29983/100000)⟩⟩, ⟨.polynomial 56, [10, 41, 38], ⟨145, true, (318661/1000000)⟩⟩, ⟨.polynomial 33, [10, 40, 36], ⟨469, true, (302131/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (302131/1000000)⟩, ⟨145, true, (318661/1000000)⟩, ⟨137, true, (29983/100000)⟩, ⟨257, true, (2933/10000)⟩, ⟨247, false, (604951/1000000)⟩, ⟨239, true, (416703/1000000)⟩, ⟨167, true, (11383/100000)⟩, ⟨127, true, (1039/4000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [10, 19, 37], ⟨569, true, (15529/50000)⟩⟩, ⟨.polynomial 36, [17, 19], ⟨235, true, (92699/500000)⟩⟩, ⟨.polynomial 37, [18, 6], ⟨234, true, (1063/8000)⟩⟩, ⟨.polynomial 38, [20], ⟨13, true, (43471/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [38, 4, 25, 68, 71, 1, 9], ⟨236, true, (5567/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [39, 5, 26, 69, 71, 62], ⟨246, true, (134733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [26, 53, 59, 1, 30, 20, 44], ⟨169, true, (128907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [11, 18, 60, 1, 32, 70, 16], ⟨69, true, (108501/500000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (108501/500000)⟩, ⟨169, true, (128907/1000000)⟩, ⟨246, true, (134733/1000000)⟩, ⟨236, true, (5567/40000)⟩, ⟨13, true, (43471/125000)⟩, ⟨234, true, (1063/8000)⟩, ⟨235, true, (92699/500000)⟩, ⟨569, true, (15529/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [38, 48, 15, 11, 41, 40], ⟨237, false, (127219/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [39, 49, 16, 12, 39], ⟨127, false, (11153/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [40, 50, 17, 13, 8, 59], ⟨357, true, (265241/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [41, 51, 18, 14, 65, 50], ⟨579, true, (110303/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [30, 22, 65, 67, 66, 20], ⟨269, true, (92273/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [42, 12, 0, 68, 42], ⟨569, false, (475443/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [43, 2, 22, 17, 43], ⟨279, false, (174693/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [43, 55, 17, 4, 13, 45], ⟨257, false, (54959/125000)⟩⟩]
def state42 : List Endpoint := [⟨257, false, (54959/125000)⟩, ⟨279, false, (174693/500000)⟩, ⟨569, false, (475443/1000000)⟩, ⟨269, true, (92273/500000)⟩, ⟨579, true, (110303/1000000)⟩, ⟨357, true, (265241/1000000)⟩, ⟨127, false, (11153/25000)⟩, ⟨237, false, (127219/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 4, 61, 5, 12, 33, 76], ⟨17, true, (80893/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 54, 5, 27, 71, 4], ⟨279, true, (89283/500000)⟩⟩, ⟨.polynomial 41, [52, 82, 10], ⟨469, false, (33083/62500)⟩⟩, ⟨.polynomial 42, [80, 2, 59], ⟨15, true, (173893/500000)⟩⟩, ⟨.polynomial 43, [15, 73, 67], ⟨237, true, (13007/40000)⟩⟩, ⟨.polynomial 52, [16, 8, 67], ⟨239, true, (416721/1000000)⟩⟩, ⟨.polynomial 44, [16, 75, 33], ⟨247, true, (42983/125000)⟩⟩, ⟨.polynomial 46, [71, 69, 16], ⟨139, true, (314907/1000000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (314907/1000000)⟩, ⟨247, true, (42983/125000)⟩, ⟨239, true, (416721/1000000)⟩, ⟨237, true, (13007/40000)⟩, ⟨15, true, (173893/500000)⟩, ⟨469, false, (33083/62500)⟩, ⟨279, true, (89283/500000)⟩, ⟨17, true, (80893/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨139, true, (314907/1000000)⟩, ⟨247, true, (42983/125000)⟩, ⟨239, true, (416721/1000000)⟩, ⟨237, true, (13007/40000)⟩, ⟨15, true, (173893/500000)⟩, ⟨469, false, (33083/62500)⟩, ⟨279, true, (89283/500000)⟩, ⟨257, false, (54959/125000)⟩, ⟨279, false, (174693/500000)⟩, ⟨569, false, (475443/1000000)⟩, ⟨579, true, (110303/1000000)⟩, ⟨127, false, (11153/25000)⟩, ⟨237, false, (127219/200000)⟩, ⟨69, true, (108501/500000)⟩, ⟨236, true, (5567/40000)⟩, ⟨13, true, (43471/125000)⟩, ⟨145, true, (318661/1000000)⟩, ⟨257, true, (2933/10000)⟩, ⟨129, true, (1167/10000)⟩, ⟨29, true, (1871/15625)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 19, 20, 25, 27, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [47, 6, 46, 45, 7], ⟨269, true, (92283/500000)⟩⟩, ⟨.polynomial 53, [60, 1, 16, 3, 28], ⟨123, true, (210443/1000000)⟩⟩, ⟨.polynomial 57, [45, 38, 44, 18, 22], ⟨148, true, (14287/62500)⟩⟩, ⟨.polynomial 54, [4, 35, 20, 38, 14], ⟨457, true, (5313/40000)⟩⟩, ⟨.polynomial 48, [5, 33, 49, 37, 12], ⟨467, true, (23257/200000)⟩⟩, ⟨.polynomial 14, [22, 34, 50, 15, 13], ⟨567, true, (107431/1000000)⟩⟩, ⟨.polynomial 17, [61, 35, 19, 39, 11], ⟨79, true, (80029/500000)⟩⟩, ⟨.polynomial 18, [53, 36, 6, 17, 16], ⟨279, true, (17857/100000)⟩⟩]
def state44 : List Endpoint := [⟨279, true, (17857/100000)⟩, ⟨79, true, (80029/500000)⟩, ⟨567, true, (107431/1000000)⟩, ⟨467, true, (23257/200000)⟩, ⟨457, true, (5313/40000)⟩, ⟨148, true, (14287/62500)⟩, ⟨123, true, (210443/1000000)⟩, ⟨269, true, (92283/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [56, 45, 40, 10, 25, 8, 29], ⟨127, true, (259843/1000000)⟩⟩, ⟨.polynomial 25, [57, 38, 40, 54, 27, 3, 32], ⟨167, true, (2277/20000)⟩⟩, ⟨.polynomial 51, [24, 9, 48], ⟨239, true, (416741/1000000)⟩⟩, ⟨.polynomial 29, [36, 3, 44], ⟨247, false, (24197/40000)⟩⟩, ⟨.polynomial 30, [59, 57, 6], ⟨257, true, (293431/1000000)⟩⟩, ⟨.polynomial 32, [53, 52, 3], ⟨137, true, (5997/20000)⟩⟩, ⟨.polynomial 56, [10, 49, 46], ⟨145, true, (12753/40000)⟩⟩, ⟨.polynomial 33, [10, 48, 44], ⟨469, true, (60457/200000)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (60457/200000)⟩, ⟨145, true, (12753/40000)⟩, ⟨137, true, (5997/20000)⟩, ⟨257, true, (293431/1000000)⟩, ⟨247, false, (24197/40000)⟩, ⟨239, true, (416741/1000000)⟩, ⟨167, true, (2277/20000)⟩, ⟨127, true, (259843/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [10, 26, 45], ⟨569, true, (155367/500000)⟩⟩, ⟨.polynomial 36, [20, 24], ⟨235, true, (185419/1000000)⟩⟩, ⟨.polynomial 37, [21, 6], ⟨234, true, (132891/1000000)⟩⟩, ⟨.polynomial 38, [23], ⟨13, true, (173893/500000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (27247/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [47, 5, 34, 77, 80, 2, 10], ⟨236, true, (8699/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [48, 6, 35, 78, 80, 71], ⟨246, true, (67381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [35, 62, 68, 1, 41, 23, 53], ⟨169, true, (32227/250000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (32227/250000)⟩, ⟨246, true, (67381/500000)⟩, ⟨236, true, (8699/62500)⟩, ⟨134, false, (27247/40000)⟩, ⟨13, true, (173893/500000)⟩, ⟨234, true, (132891/1000000)⟩, ⟨235, true, (185419/1000000)⟩, ⟨569, true, (155367/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [12, 19, 69, 1, 43, 79, 17], ⟨69, true, (217009/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [49, 57, 16, 12, 49], ⟨127, false, (445989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [50, 58, 17, 13, 8, 67], ⟨357, true, (33169/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [51, 59, 18, 14, 25, 49], ⟨137, false, (111523/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [52, 60, 19, 15, 74, 59], ⟨579, true, (55159/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [36, 23, 74, 76, 75, 21], ⟨269, true, (184567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [53, 13, 0, 77, 53], ⟨569, false, (237711/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [54, 2, 23, 18, 54], ⟨279, false, (8731/25000)⟩⟩]
def state47 : List Endpoint := [⟨279, false, (8731/25000)⟩, ⟨569, false, (237711/500000)⟩, ⟨269, true, (184567/1000000)⟩, ⟨579, true, (55159/500000)⟩, ⟨137, false, (111523/250000)⟩, ⟨357, true, (33169/125000)⟩, ⟨127, false, (445989/1000000)⟩, ⟨69, true, (217009/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [54, 64, 18, 5, 14, 56], ⟨257, false, (439651/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [55, 65, 19, 6, 55], ⟨357, false, (96729/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 5, 71, 7, 14, 38, 86], ⟨17, true, (40449/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [7, 25, 74, 75, 79, 20, 31], ⟨456, true, (20771/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [5, 65, 7, 30, 82, 6], ⟨279, true, (22323/125000)⟩⟩, ⟨.polynomial 59, [93, 91, 1], ⟨45, true, (44021/125000)⟩⟩, ⟨.polynomial 41, [64, 94, 13], ⟨469, false, (529321/1000000)⟩⟩, ⟨.polynomial 42, [92, 4, 71], ⟨15, true, (86949/250000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (86949/250000)⟩, ⟨469, false, (529321/1000000)⟩, ⟨45, true, (44021/125000)⟩, ⟨279, true, (22323/125000)⟩, ⟨456, true, (20771/125000)⟩, ⟨17, true, (40449/250000)⟩, ⟨357, false, (96729/200000)⟩, ⟨257, false, (439651/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨15, true, (86949/250000)⟩, ⟨469, false, (529321/1000000)⟩, ⟨45, true, (44021/125000)⟩, ⟨279, true, (22323/125000)⟩, ⟨357, false, (96729/200000)⟩, ⟨257, false, (439651/1000000)⟩, ⟨279, false, (8731/25000)⟩, ⟨569, false, (237711/500000)⟩, ⟨269, true, (184567/1000000)⟩, ⟨579, true, (55159/500000)⟩, ⟨127, false, (445989/1000000)⟩, ⟨69, true, (217009/1000000)⟩, ⟨169, true, (32227/250000)⟩, ⟨246, true, (67381/500000)⟩, ⟨236, true, (8699/62500)⟩, ⟨134, false, (27247/40000)⟩, ⟨13, true, (173893/500000)⟩, ⟨234, true, (132891/1000000)⟩, ⟨145, true, (12753/40000)⟩, ⟨137, true, (5997/20000)⟩, ⟨257, true, (293431/1000000)⟩, ⟨467, true, (23257/200000)⟩, ⟨148, true, (14287/62500)⟩, ⟨129, true, (1167/10000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 35, 37, 58, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 99] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [14, 46, 41], ⟨237, true, (5081/15625)⟩⟩, ⟨.polynomial 52, [15, 9, 41], ⟨239, true, (416751/1000000)⟩⟩, ⟨.polynomial 44, [15, 48, 23], ⟨247, true, (344047/1000000)⟩⟩, ⟨.polynomial 46, [45, 43, 15], ⟨139, true, (78727/250000)⟩⟩, ⟨.polynomial 8, [52, 7, 51, 50, 9], ⟨269, true, (92289/500000)⟩⟩, ⟨.polynomial 53, [62, 1, 21, 3, 34], ⟨123, true, (42093/200000)⟩⟩, ⟨.polynomial 60, [23, 28, 56, 50, 21], ⟨248, true, (107353/1000000)⟩⟩, ⟨.polynomial 57, [52, 45, 51, 25, 31], ⟨148, true, (228641/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (228641/1000000)⟩, ⟨248, true, (107353/1000000)⟩, ⟨123, true, (42093/200000)⟩, ⟨269, true, (92289/500000)⟩, ⟨139, true, (78727/250000)⟩, ⟨247, true, (344047/1000000)⟩, ⟨239, true, (416751/1000000)⟩, ⟨237, true, (5081/15625)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [5, 42, 28, 45, 18], ⟨457, true, (13293/100000)⟩⟩, ⟨.polynomial 14, [29, 40, 55, 18, 15], ⟨567, true, (21503/200000)⟩⟩, ⟨.polynomial 17, [64, 41, 21, 45, 11], ⟨79, true, (160061/1000000)⟩⟩, ⟨.polynomial 18, [58, 42, 6, 20, 18], ⟨279, true, (178587/1000000)⟩⟩, ⟨.polynomial 61, [55, 58, 46, 26, 31, 60, 16], ⟨126, true, (21787/100000)⟩⟩, ⟨.polynomial 22, [62, 54, 47, 27, 33, 55, 23], ⟨356, true, (234927/1000000)⟩⟩, ⟨.polynomial 55, [63, 53, 48, 12, 34, 10, 39], ⟨127, true, (129951/500000)⟩⟩, ⟨.polynomial 25, [64, 46, 48, 61, 38, 5, 42], ⟨167, true, (113863/1000000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (113863/1000000)⟩, ⟨127, true, (129951/500000)⟩, ⟨356, true, (234927/1000000)⟩, ⟨126, true, (21787/100000)⟩, ⟨279, true, (178587/1000000)⟩, ⟨79, true, (160061/1000000)⟩, ⟨567, true, (21503/200000)⟩, ⟨457, true, (13293/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [69, 5, 25], ⟨59, true, (363379/1000000)⟩⟩, ⟨.polynomial 51, [31, 12, 57], ⟨239, true, (208381/500000)⟩⟩, ⟨.polynomial 30, [66, 64, 8], ⟨257, true, (58703/200000)⟩⟩, ⟨.polynomial 32, [61, 60, 3], ⟨137, true, (299863/1000000)⟩⟩, ⟨.polynomial 56, [11, 57, 54], ⟨145, true, (31893/100000)⟩⟩, ⟨.polynomial 34, [55, 11, 5], ⟨156, true, (157189/500000)⟩⟩, ⟨.polynomial 35, [12, 31, 53], ⟨569, true, (310833/1000000)⟩⟩, ⟨.polynomial 36, [22, 28], ⟨235, true, (18543/100000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (18543/100000)⟩, ⟨569, true, (310833/1000000)⟩, ⟨156, true, (157189/500000)⟩, ⟨145, true, (31893/100000)⟩, ⟨137, true, (299863/1000000)⟩, ⟨257, true, (58703/200000)⟩, ⟨239, true, (208381/500000)⟩, ⟨59, true, (363379/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [24], ⟨13, true, (86949/250000)⟩⟩, ⟨.polynomial 58, [4], ⟨134, false, (68107/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [54, 60, 11, 7, 2, 69], ⟨357, true, (16589/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [55, 61, 12, 8, 21, 53], ⟨137, false, (446001/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [56, 62, 13, 9, 21, 66, 20], ⟨478, true, (142431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [57, 63, 14, 10, 76, 62], ⟨579, true, (110327/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [35, 20, 76, 78, 77, 18], ⟨269, true, (184579/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [58, 8, 0, 79, 58], ⟨569, false, (47541/100000)⟩⟩]
def state52 : List Endpoint := [⟨569, false, (47541/100000)⟩, ⟨269, true, (184579/1000000)⟩, ⟨579, true, (110327/1000000)⟩, ⟨478, true, (142431/1000000)⟩, ⟨137, false, (446001/1000000)⟩, ⟨357, true, (16589/62500)⟩, ⟨134, false, (68107/100000)⟩, ⟨13, true, (86949/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨569, false, (47541/100000)⟩, ⟨269, true, (184579/1000000)⟩, ⟨579, true, (110327/1000000)⟩, ⟨478, true, (142431/1000000)⟩, ⟨137, false, (446001/1000000)⟩, ⟨357, true, (16589/62500)⟩, ⟨134, false, (68107/100000)⟩, ⟨13, true, (86949/250000)⟩, ⟨569, true, (310833/1000000)⟩, ⟨156, true, (157189/500000)⟩, ⟨145, true, (31893/100000)⟩, ⟨137, true, (299863/1000000)⟩, ⟨257, true, (58703/200000)⟩, ⟨239, true, (208381/500000)⟩, ⟨59, true, (363379/1000000)⟩, ⟨167, true, (113863/1000000)⟩, ⟨356, true, (234927/1000000)⟩, ⟨126, true, (21787/100000)⟩, ⟨567, true, (21503/200000)⟩, ⟨148, true, (228641/1000000)⟩, ⟨139, true, (78727/250000)⟩, ⟨15, true, (86949/250000)⟩, ⟨45, true, (44021/125000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 28, 32, 34, 56, 57, 58, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, true⟩, [25, 9, 37, 16, 23, 6], ⟨346, false, (39699/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [26, 10, 38, 17, 26], ⟨356, false, (469117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [27, 31, 13, 7, 27], ⟨357, false, (30227/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [27, 5, 37, 8, 10, 24, 47], ⟨17, true, (161801/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 19, 40, 41, 42, 23, 7], ⟨468, true, (131591/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [5, 32, 7, 23, 45, 6], ⟨279, true, (35719/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,9, true⟩, [6, 33, 8, 24, 6], ⟨579, false, (54979/200000)⟩⟩]
def state53 : List Endpoint := [⟨579, false, (54979/200000)⟩, ⟨279, true, (35719/200000)⟩, ⟨468, true, (131591/1000000)⟩, ⟨17, true, (161801/1000000)⟩, ⟨357, false, (30227/62500)⟩, ⟨356, false, (469117/1000000)⟩, ⟨346, false, (39699/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-86949/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-363379/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-208381/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((68107/100000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-78727/250000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-228641/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((68107/100000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-131591/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-310833/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-110327/1000000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-161801/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-234927/1000000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-16589/62500),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-184579/1000000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-35719/200000),[])]
def factor25 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-21787/100000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-58703/200000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,5,1) [6, 7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (-1,[4, 11]), (1,[2, 11]), (1,[10]), ((-93/125),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,7,9,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[2, 9]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (565504/390625)
end CoordinateRelation40
def factor40 : Polynomial := [((220/251),[2, 11]), ((56004004/98046875),[0, 2]), ((-56004004/98046875),[0, 10]), ((-565504/390625),[4, 11]), ((565504/390625),[10]), ((-565504/390625),[2])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (5517801/4000000)
end CoordinateRelation41
def factor41 : Polynomial := [((220/251),[2, 11]), ((-504968051/1004000000),[5, 10]), ((504968051/1004000000),[2, 5]), ((-5517801/4000000),[4, 11]), ((5517801/4000000),[10]), ((-5517801/4000000),[2])]
def factor42 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor47 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor48 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((39699/100000),[])]
def factor49 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-157189/500000),[])]
def factor50 : Polynomial := [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12]), ((54979/200000),[])]
def factor51 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-299863/1000000),[])]
def factor52 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((469117/1000000),[])]
def factor53 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((30227/62500),[])]
def factor54 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor55 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor56 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor57 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (86949/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((86949/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (363379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((363379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (208381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((208381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨134, false, (68107/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((68107/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (78727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((78727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (228641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((228641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (31893/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((31893/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (131591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((131591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (310833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((310833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (110327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((110327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (161801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((161801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (234927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((234927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (16589/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((16589/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (184579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((184579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (35719/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((35719/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (21787/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((21787/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (58703/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((58703/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,5,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (2967/5000) (565504/390625)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (2967/5000) (44021/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (44021/125000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (5647/10000) (5517801/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (5647/10000) (31893/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (31893/100000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (39699/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((39699/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (157189/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((157189/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, false, (54979/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((54979/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (299863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((299863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (469117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((469117/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (30227/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((30227/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((6767/50000),(31587/125000)), ((37743/250000),(98661/500000)), ((418049/500000),(419063/500000)), ((333223/500000),(339919/500000)), ((418049/500000),(419063/500000)), ((687449/1000000),(721203/1000000)), ((35439/100000),(114577/250000)), ((207437/500000),(538659/1000000)), ((375293/1000000),(222933/500000)), ((769589/1000000),(78589/100000)), ((491629/500000),(494707/500000)), ((6767/50000),(14513/100000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]

def box0 : Box := [((31/251),(144657/500000)), ((31/251),(459733/1000000)), ((540267/1000000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((520309/1000000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(57739/125000)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(520309/1000000)⟩, ⟨1,0,false,(144657/500000)⟩, ⟨1,13,true,(85467/100000)⟩, ⟨2,4,true,(67261/125000)⟩, ⟨2,12,false,(57739/125000)⟩, ⟨3,1,false,(459733/1000000)⟩, ⟨3,2,true,(540267/1000000)⟩, ⟨4,4,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(144657/500000)), ((31/251),(459733/1000000)), ((540267/1000000),(220/251)), ((23343/55000),(353813/500000)), ((163501/200000),(220/251)), ((562113/1000000),(809203/1000000)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((44447/62500),1), ((31/251),(561427/1000000)), ((31/251),(36499/200000)), ((42923/50000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(36499/200000)⟩, ⟨4,13,true,(42923/50000)⟩, ⟨5,5,true,(562113/1000000)⟩, ⟨6,10,true,(44447/62500)⟩, ⟨7,3,false,(156459/200000)⟩, ⟨8,5,false,(809203/1000000)⟩, ⟨9,11,false,(561427/1000000)⟩, ⟨10,3,false,(353813/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(144657/500000)), ((31/251),(459733/1000000)), ((540267/1000000),(220/251)), ((23343/55000),(353813/500000)), ((163501/200000),(220/251)), ((562113/1000000),(98401/125000)), ((137859/500000),(693863/1000000)), ((292127/1000000),(587201/1000000)), ((48757/200000),(161721/250000)), ((543329/1000000),(210457/250000)), ((44447/62500),1), ((31/251),(531861/1000000)), ((31/251),(36499/200000)), ((42923/50000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(98401/125000)⟩, ⟨12,11,false,(531861/1000000)⟩, ⟨13,7,false,(587201/1000000)⟩, ⟨14,9,false,(426741/500000)⟩, ⟨15,8,true,(40911/200000)⟩, ⟨16,8,true,(48757/200000)⟩, ⟨17,9,false,(210457/250000)⟩, ⟨18,6,true,(137859/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(144657/500000)), ((31/251),(459733/1000000)), ((540267/1000000),(220/251)), ((23343/55000),(353813/500000)), ((163501/200000),(220/251)), ((562113/1000000),(98401/125000)), ((77021/250000),(20049/31250)), ((77303/250000),(587201/1000000)), ((3021/10000),(611071/1000000)), ((570971/1000000),(210457/250000)), ((44447/62500),1), ((31/251),(531861/1000000)), ((31/251),(36499/200000)), ((42923/50000),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(686343/1000000)⟩, ⟨20,8,true,(4514/15625)⟩, ⟨21,6,false,(20049/31250)⟩, ⟨22,8,false,(611071/1000000)⟩, ⟨23,6,true,(77021/250000)⟩, ⟨24,8,true,(3021/10000)⟩, ⟨25,9,true,(570971/1000000)⟩, ⟨26,7,true,(77303/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(144657/500000)), ((31/251),(459733/1000000)), ((163501/200000),(840787/1000000)), ((158277/250000),(353813/500000)), ((163501/200000),(220/251)), ((562113/1000000),(98401/125000)), ((154071/500000),(284451/500000)), ((77303/250000),(587201/1000000)), ((3021/10000),(25853/50000)), ((570971/1000000),(210457/250000)), ((44447/62500),1), ((31/251),(198023/1000000)), ((31/251),(36499/200000)), ((42923/50000),1)]
def cutGroup4 : List Cut := [⟨27,6,false,(9554/15625)⟩, ⟨28,6,false,(284451/500000)⟩, ⟨29,6,true,(154071/500000)⟩, ⟨30,8,false,(25853/50000)⟩, ⟨31,2,true,(163501/200000)⟩, ⟨32,2,false,(840787/1000000)⟩, ⟨32,3,true,(158277/250000)⟩, ⟨32,11,false,(198023/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(55521/200000)), ((140123/1000000),(459733/1000000)), ((163501/200000),(840787/1000000)), ((158277/250000),(353813/500000)), ((163501/200000),(840787/1000000)), ((158277/250000),(98401/125000)), ((154071/500000),(284451/500000)), ((77303/250000),(587201/1000000)), ((302757/1000000),(25853/50000)), ((579719/1000000),(210457/250000)), ((728547/1000000),1), ((31/251),(198023/1000000)), ((140123/1000000),(36499/200000)), ((42923/50000),1)]
def cutGroup5 : List Cut := [⟨33,4,false,(840787/1000000)⟩, ⟨34,0,false,(55521/200000)⟩, ⟨34,5,true,(158277/250000)⟩, ⟨34,12,true,(140123/1000000)⟩, ⟨35,1,true,(140123/1000000)⟩, ⟨36,10,true,(728547/1000000)⟩, ⟨37,9,true,(579719/1000000)⟩, ⟨38,8,true,(302757/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132731/1000000),(31587/125000)), ((71049/500000),(459733/1000000)), ((163501/200000),(840787/1000000)), ((158277/250000),(353813/500000)), ((163501/200000),(840787/1000000)), ((321167/500000),(98401/125000)), ((154071/500000),(284451/500000)), ((77303/250000),(72869/125000)), ((302757/1000000),(25853/50000)), ((579719/1000000),(210457/250000)), ((432683/500000),1), ((31/251),(198023/1000000)), ((140123/1000000),(36499/200000)), ((179369/200000),1)]
def cutGroup6 : List Cut := [⟨39,7,false,(72869/125000)⟩, ⟨40,10,true,(429691/500000)⟩, ⟨41,10,true,(432683/500000)⟩, ⟨42,0,true,(132731/1000000)⟩, ⟨43,1,true,(71049/500000)⟩, ⟨1,0,false,(31587/125000)⟩, ⟨1,13,true,(179369/200000)⟩, ⟨44,5,true,(321167/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132731/1000000),(31587/125000)), ((37743/250000),(74229/200000)), ((163501/200000),(840787/1000000)), ((158277/250000),(353813/500000)), ((418049/500000),(840787/1000000)), ((687449/1000000),(98401/125000)), ((154071/500000),(284451/500000)), ((77303/250000),(72869/125000)), ((302757/1000000),(25853/50000)), ((579719/1000000),(210457/250000)), ((432683/500000),1), ((66553/500000),(198023/1000000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]
def cutGroup7 : List Cut := [⟨44,12,true,(71049/500000)⟩, ⟨45,1,false,(74229/200000)⟩, ⟨45,11,true,(66553/500000)⟩, ⟨4,4,true,(418049/500000)⟩, ⟨4,12,false,(146787/1000000)⟩, ⟨4,13,true,(198003/200000)⟩, ⟨5,1,true,(37743/250000)⟩, ⟨5,5,true,(687449/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132731/1000000),(31587/125000)), ((37743/250000),(74229/200000)), ((163501/200000),(419063/500000)), ((333223/500000),(339919/500000)), ((418049/500000),(839703/1000000)), ((687449/1000000),(756819/1000000)), ((154071/500000),(284451/500000)), ((77303/250000),(72869/125000)), ((302757/1000000),(25853/50000)), ((579719/1000000),(210457/250000)), ((491629/500000),(494707/500000)), ((66553/500000),(198023/1000000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]
def cutGroup8 : List Cut := [⟨6,2,false,(419063/500000)⟩, ⟨6,3,true,(642709/1000000)⟩, ⟨6,10,true,(491629/500000)⟩, ⟨7,3,false,(339919/500000)⟩, ⟨8,5,false,(756819/1000000)⟩, ⟨46,3,true,(333223/500000)⟩, ⟨46,4,false,(839703/1000000)⟩, ⟨46,10,false,(494707/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((132731/1000000),(31587/125000)), ((37743/250000),(74229/200000)), ((163501/200000),(419063/500000)), ((333223/500000),(339919/500000)), ((418049/500000),(839703/1000000)), ((687449/1000000),(365193/500000)), ((310219/1000000),(284451/500000)), ((322813/1000000),(538659/1000000)), ((302757/1000000),(25853/50000)), ((12389/20000),(210457/250000)), ((491629/500000),(494707/500000)), ((66553/500000),(14513/100000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]
def cutGroup9 : List Cut := [⟨46,11,false,(14513/100000)⟩, ⟨11,5,false,(365193/500000)⟩, ⟨13,7,false,(554429/1000000)⟩, ⟨47,7,true,(322813/1000000)⟩, ⟨48,6,true,(310219/1000000)⟩, ⟨49,7,false,(538659/1000000)⟩, ⟨50,9,true,(593477/1000000)⟩, ⟨51,9,true,(12389/20000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((132731/1000000),(31587/125000)), ((37743/250000),(74229/200000)), ((163501/200000),(419063/500000)), ((333223/500000),(339919/500000)), ((418049/500000),(839703/1000000)), ((687449/1000000),(721203/1000000)), ((35439/100000),(284451/500000)), ((207437/500000),(538659/1000000)), ((34539/100000),(25853/50000)), ((769589/1000000),(78589/100000)), ((491629/500000),(494707/500000)), ((66553/500000),(14513/100000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]
def cutGroup10 : List Cut := [⟨17,9,false,(78589/100000)⟩, ⟨18,6,true,(41457/125000)⟩, ⟨20,8,true,(84841/250000)⟩, ⟨52,6,true,(35439/100000)⟩, ⟨53,8,true,(34539/100000)⟩, ⟨25,5,false,(721203/1000000)⟩, ⟨25,9,true,(769589/1000000)⟩, ⟨26,7,true,(207437/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((6767/50000),(31587/125000)), ((37743/250000),(74229/200000)), ((418049/500000),(419063/500000)), ((333223/500000),(339919/500000)), ((418049/500000),(419063/500000)), ((687449/1000000),(721203/1000000)), ((35439/100000),(114577/250000)), ((207437/500000),(538659/1000000)), ((375293/1000000),(222933/500000)), ((769589/1000000),(78589/100000)), ((491629/500000),(494707/500000)), ((66553/500000),(14513/100000)), ((71049/500000),(146787/1000000)), ((198003/200000),1)]
def cutGroup11 : List Cut := [⟨27,6,false,(265269/500000)⟩, ⟨28,6,false,(114577/250000)⟩, ⟨54,8,false,(470341/1000000)⟩, ⟨30,8,false,(222933/500000)⟩, ⟨55,8,true,(375293/1000000)⟩, ⟨31,2,true,(418049/500000)⟩, ⟨31,4,false,(419063/500000)⟩, ⟨56,0,true,(6767/50000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨57,1,false,(98661/500000)⟩, ⟨57,11,true,(6767/50000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor32.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor32 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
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
  exact coordinate_false p hbox hs hstate53


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpppmm
