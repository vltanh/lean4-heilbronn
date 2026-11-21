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

/-! The scalar contradiction of the BC/FS route BoundsRpmmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmppmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨469, false, (38094171673/63001000000)⟩, ⟨139, false, (10672107295711/15687500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (38354529695491/251000000000000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (38094171673/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((38094171673/63001000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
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
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252816474597/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252816474597/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 7 0 3 1 9
def clause : Clause := [[(-1,[13, 679]), (-1,[139, 67]), (-1,[19, 367]), (1,[39, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(-1,[46, 569]), (-1,[56, 469]), (1,[69, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 58, 23], ⟨69, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [6, 50, 24], ⟨269, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [43, 34, 24], ⟨349, true, (169403/500000)⟩⟩, ⟨.polynomial 3, [71, 56, 69, 60, 15], ⟨29, true, (52779/500000)⟩⟩, ⟨.polynomial 4, [67, 59, 66, 62, 17], ⟨36, true, (109519/1000000)⟩⟩, ⟨.polynomial 5, [54, 50, 52, 51, 11], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [45, 39, 44, 43, 7], ⟨356, true, (66507/500000)⟩⟩, ⟨.polynomial 7, [75, 30, 65, 54, 18], ⟨246, true, (26061/200000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (26061/200000)⟩, ⟨356, true, (66507/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨36, true, (109519/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨349, true, (169403/500000)⟩, ⟨269, false, (100899/200000)⟩, ⟨69, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 29, 62, 47, 18], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 9, [1, 28, 55, 32, 7], ⟨456, true, (123493/1000000)⟩⟩, ⟨.polynomial 10, [6, 35, 63, 57, 21], ⟨129, true, (22397/200000)⟩⟩, ⟨.polynomial 11, [7, 34, 68, 5, 16], ⟨69, true, (68719/500000)⟩⟩, ⟨.polynomial 12, [69, 28, 0, 34, 12], ⟨79, true, (127879/1000000)⟩⟩, ⟨.polynomial 13, [65, 71, 6, 81, 59, 76, 26], ⟨236, true, (53353/500000)⟩⟩, ⟨.polynomial 14, [60, 71, 33, 82, 59, 72, 27], ⟨269, true, (19611/100000)⟩⟩, ⟨.polynomial 15, [34, 78, 48, 75, 53, 73, 26], ⟨356, true, (155863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (155863/1000000)⟩, ⟨269, true, (19611/100000)⟩, ⟨236, true, (53353/500000)⟩, ⟨79, true, (127879/1000000)⟩, ⟨69, true, (68719/500000)⟩, ⟨129, true, (22397/200000)⟩, ⟨456, true, (123493/1000000)⟩, ⟨357, true, (172429/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [38, 78, 48, 76, 13, 70, 25], ⟨347, true, (40423/250000)⟩⟩, ⟨.polynomial 17, [7, 83, 63, 76, 9, 73, 23], ⟨16, true, (106937/1000000)⟩⟩, ⟨.polynomial 18, [76, 63, 41, 85, 75, 64, 24], ⟨69, true, (100683/500000)⟩⟩, ⟨.polynomial 18, [77, 64, 42, 86, 76, 65, 18], ⟨245, true, (9291/31250)⟩⟩, ⟨.polynomial 19, [76, 52, 41, 81, 74, 55, 22], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 20, [1, 54, 67, 18, 13, 59, 28], ⟨456, true, (63423/500000)⟩⟩, ⟨.polynomial 21, [89, 44, 76, 69, 86, 50, 33], ⟨257, true, (26611/250000)⟩⟩, ⟨.polynomial 22, [91, 42, 80, 69, 19, 1, 28], ⟨56, true, (17507/125000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (17507/125000)⟩, ⟨257, true, (26611/250000)⟩, ⟨456, true, (63423/500000)⟩, ⟨17, true, (6461/62500)⟩, ⟨245, true, (9291/31250)⟩, ⟨69, true, (100683/500000)⟩, ⟨16, true, (106937/1000000)⟩, ⟨347, true, (40423/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [92, 40, 81, 68, 20, 48, 29], ⟨67, true, (25471/250000)⟩⟩, ⟨.polynomial 24, [83, 1, 3], ⟨45, true, (179951/500000)⟩⟩, ⟨.polynomial 25, [84, 8, 53], ⟨14, true, (292937/1000000)⟩⟩, ⟨.polynomial 26, [85, 2, 51], ⟨47, true, (71971/250000)⟩⟩, ⟨.polynomial 27, [82, 7, 49], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 28, [83, 16, 47], ⟨59, true, (313879/1000000)⟩⟩, ⟨.polynomial 29, [16, 76, 14], ⟨235, true, (355569/1000000)⟩⟩, ⟨.polynomial 30, [23, 77, 9], ⟨245, true, (350151/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (350151/1000000)⟩, ⟨235, true, (355569/1000000)⟩, ⟨59, true, (313879/1000000)⟩, ⟨15, true, (9043/31250)⟩, ⟨47, true, (71971/250000)⟩, ⟨14, true, (292937/1000000)⟩, ⟨45, true, (179951/500000)⟩, ⟨67, true, (25471/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [15, 64, 54], ⟨349, true, (86923/250000)⟩⟩, ⟨.polynomial 32, [24, 65, 51], ⟨359, true, (358429/1000000)⟩⟩, ⟨.polynomial 33, [3, 40], ⟨234, true, (57871/500000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 35, [67], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 36, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [53, 72, 13, 33, 12, 81, 68], ⟨456, true, (130749/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [52, 0, 15, 97, 108, 4, 8], ⟨236, true, (26601/200000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (26601/200000)⟩, ⟨456, true, (130749/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨234, true, (57871/500000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨349, true, (86923/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (26601/200000)⟩, ⟨456, true, (130749/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨359, true, (358429/1000000)⟩, ⟨349, true, (86923/250000)⟩, ⟨245, true, (350151/1000000)⟩, ⟨59, true, (313879/1000000)⟩, ⟨15, true, (9043/31250)⟩, ⟨47, true, (71971/250000)⟩, ⟨14, true, (292937/1000000)⟩, ⟨56, true, (17507/125000)⟩, ⟨257, true, (26611/250000)⟩, ⟨17, true, (6461/62500)⟩, ⟨69, true, (100683/500000)⟩, ⟨269, true, (19611/100000)⟩, ⟨79, true, (127879/1000000)⟩, ⟨129, true, (22397/200000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨246, true, (26061/200000)⟩, ⟨29, true, (52779/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 16, 17, 19, 21, 25, 27, 29, 31, 32, 36, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 80, 82, 83, 86, 87, 88, 90, 91, 93, 94, 97, 98, 103, 104, 105, 106, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [32, 1, 12, 66, 31, 46], ⟨469, false, (543301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [32, 42, 16, 67, 68, 7], ⟨346, true, (1657/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 41, 16, 66, 69, 59, 58], ⟨347, true, (47411/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [32, 39, 20, 67, 72, 61, 19], ⟨267, true, (107529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [32, 56, 0, 4, 11, 61, 52], ⟨456, true, (26841/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [31, 0, 63, 25, 75, 16, 14], ⟨16, true, (157033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [32, 1, 64, 26, 74, 16, 70], ⟨67, true, (59633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [33, 2, 65, 27, 28, 72, 15], ⟨69, true, (22421/100000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (22421/100000)⟩, ⟨67, true, (59633/500000)⟩, ⟨16, true, (157033/1000000)⟩, ⟨456, true, (26841/200000)⟩, ⟨267, true, (107529/1000000)⟩, ⟨347, true, (47411/250000)⟩, ⟨346, true, (1657/12500)⟩, ⟨469, false, (543301/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 53, 62, 6, 81, 80, 78], ⟨26, true, (3179/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [32, 48, 62, 28, 82, 80, 79], ⟨27, true, (59339/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 46, 60, 29, 14, 19, 73], ⟨17, true, (141507/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [10, 45, 51, 53, 70, 27], ⟨279, true, (30473/200000)⟩⟩, ⟨.polynomial 37, [78, 24, 7], ⟨45, true, (367261/1000000)⟩⟩, ⟨.polynomial 38, [79, 7, 58], ⟨14, true, (343033/1000000)⟩⟩, ⟨.polynomial 0, [45, 80, 6], ⟨469, false, (13053/25000)⟩⟩, ⟨.polynomial 39, [79, 4, 54], ⟨15, true, (327507/1000000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (327507/1000000)⟩, ⟨469, false, (13053/25000)⟩, ⟨14, true, (343033/1000000)⟩, ⟨45, true, (367261/1000000)⟩, ⟨279, true, (30473/200000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨27, true, (59339/500000)⟩, ⟨26, true, (3179/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [16, 32, 67], ⟨239, true, (84423/200000)⟩⟩, ⟨.polynomial 41, [37, 75, 12], ⟨245, true, (35751/100000)⟩⟩, ⟨.polynomial 42, [31, 6, 54], ⟨259, true, (351809/1000000)⟩⟩, ⟨.polynomial 2, [16, 69, 59], ⟨349, true, (93911/250000)⟩⟩, ⟨.polynomial 43, [82, 79, 3, 80, 44], ⟨234, true, (14803/125000)⟩⟩, ⟨.polynomial 44, [0, 68, 3, 76, 23], ⟨248, true, (72323/500000)⟩⟩, ⟨.polynomial 12, [87, 56, 14, 62, 7], ⟨79, true, (163551/1000000)⟩⟩, ⟨.polynomial 14, [81, 88, 60, 95, 4, 89, 55], ⟨269, true, (205923/1000000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (205923/1000000)⟩, ⟨79, true, (163551/1000000)⟩, ⟨248, true, (72323/500000)⟩, ⟨234, true, (14803/125000)⟩, ⟨349, true, (93911/250000)⟩, ⟨259, true, (351809/1000000)⟩, ⟨245, true, (35751/100000)⟩, ⟨239, true, (84423/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨269, true, (205923/1000000)⟩, ⟨79, true, (163551/1000000)⟩, ⟨248, true, (72323/500000)⟩, ⟨349, true, (93911/250000)⟩, ⟨245, true, (35751/100000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨469, false, (13053/25000)⟩, ⟨14, true, (343033/1000000)⟩, ⟨45, true, (367261/1000000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨27, true, (59339/500000)⟩, ⟨26, true, (3179/31250)⟩, ⟨69, true, (22421/100000)⟩, ⟨67, true, (59633/500000)⟩, ⟨267, true, (107529/1000000)⟩, ⟨236, true, (26601/200000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨56, true, (17507/125000)⟩, ⟨129, true, (22397/200000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨246, true, (26061/200000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 24, 26, 29, 36, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 75, 76, 78, 79, 82, 83, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [36, 59, 47, 8, 17, 58, 30], ⟨356, true, (174443/1000000)⟩⟩, ⟨.polynomial 45, [34, 9, 40, 19, 41, 57, 29], ⟨467, true, (277/2500)⟩⟩, ⟨.polynomial 20, [6, 49, 53, 5, 23, 19, 29], ⟨456, true, (2384/15625)⟩⟩, ⟨.polynomial 21, [64, 42, 59, 55, 13, 47, 33], ⟨257, true, (10929/100000)⟩⟩, ⟨.polynomial 22, [66, 40, 61, 55, 26, 1, 29], ⟨56, true, (28631/200000)⟩⟩, ⟨.polynomial 46, [58, 38, 46, 19, 24, 3, 30], ⟨167, true, (24289/250000)⟩⟩, ⟨.polynomial 24, [64, 1, 3], ⟨45, true, (388731/1000000)⟩⟩, ⟨.polynomial 26, [65, 20, 5], ⟨47, true, (161533/500000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (161533/500000)⟩, ⟨45, true, (388731/1000000)⟩, ⟨167, true, (24289/250000)⟩, ⟨56, true, (28631/200000)⟩, ⟨257, true, (10929/100000)⟩, ⟨456, true, (2384/15625)⟩, ⟨467, true, (277/2500)⟩, ⟨356, true, (174443/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [64, 9, 43], ⟨59, true, (349551/1000000)⟩⟩, ⟨.polynomial 29, [24, 60, 8], ⟨235, true, (6257/15625)⟩⟩, ⟨.polynomial 47, [59, 58, 4], ⟨137, true, (70789/250000)⟩⟩, ⟨.polynomial 48, [9, 50, 44], ⟨469, true, (371/1250)⟩⟩, ⟨.polynomial 33, [2, 38], ⟨234, true, (130351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 10, 8, 71, 76, 0, 3], ⟨236, true, (142187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [44, 2, 26, 72, 76, 66], ⟨246, true, (8357/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [44, 53, 24, 71, 8, 61], ⟨457, true, (9409/100000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (9409/100000)⟩, ⟨246, true, (8357/62500)⟩, ⟨236, true, (142187/1000000)⟩, ⟨234, true, (130351/1000000)⟩, ⟨469, true, (371/1250)⟩, ⟨137, true, (70789/250000)⟩, ⟨235, true, (6257/15625)⟩, ⟨59, true, (349551/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [44, 51, 17, 72, 27, 67, 16], ⟨267, true, (55071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [43, 14, 68, 2, 77, 24, 22], ⟨16, true, (10759/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [44, 15, 69, 3, 28, 10, 74], ⟨67, true, (64843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [45, 16, 70, 4, 41, 76, 10], ⟨69, true, (29019/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 58, 9, 40, 83, 81, 80], ⟨27, true, (5953/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 54, 60, 19, 28, 3, 76], ⟨17, true, (9477/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [28, 55, 61, 20, 74, 22], ⟨279, true, (80147/500000)⟩⟩, ⟨.polynomial 38, [81, 5, 66], ⟨14, true, (5596/15625)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (5596/15625)⟩, ⟨279, true, (80147/500000)⟩, ⟨17, true, (9477/62500)⟩, ⟨27, true, (5953/50000)⟩, ⟨69, true, (29019/125000)⟩, ⟨67, true, (64843/500000)⟩, ⟨16, true, (10759/62500)⟩, ⟨267, true, (55071/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [54, 82, 4], ⟨469, false, (257089/500000)⟩⟩, ⟨.polynomial 39, [81, 3, 63], ⟨15, true, (10551/31250)⟩⟩, ⟨.polynomial 40, [12, 26, 73], ⟨239, true, (44111/100000)⟩⟩, ⟨.polynomial 41, [12, 78, 24], ⟨245, true, (47411/125000)⟩⟩, ⟨.polynomial 42, [24, 5, 63], ⟨259, true, (45323/125000)⟩⟩, ⟨.polynomial 49, [13, 71, 67], ⟨145, true, (28009/100000)⟩⟩, ⟨.polynomial 43, [84, 82, 3, 32, 54], ⟨234, true, (2288/15625)⟩⟩, ⟨.polynomial 44, [0, 76, 3, 81, 47], ⟨248, true, (159777/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (159777/1000000)⟩, ⟨234, true, (2288/15625)⟩, ⟨145, true, (28009/100000)⟩, ⟨259, true, (45323/125000)⟩, ⟨245, true, (47411/125000)⟩, ⟨239, true, (44111/100000)⟩, ⟨15, true, (10551/31250)⟩, ⟨469, false, (257089/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 50, [25, 70, 88, 2, 61], ⟨457, true, (23561/250000)⟩⟩, ⟨.polynomial 12, [90, 66, 13, 72, 8], ⟨79, true, (83757/500000)⟩⟩, ⟨.polynomial 51, [86, 67, 34, 73, 9], ⟨279, true, (16277/100000)⟩⟩, ⟨.polynomial 14, [86, 92, 71, 97, 6, 93, 66], ⟨269, true, (1659/8000)⟩⟩, ⟨.polynomial 15, [72, 95, 83, 29, 53, 94, 66], ⟨356, true, (88411/500000)⟩⟩, ⟨.polynomial 45, [70, 30, 76, 32, 25, 93, 65], ⟨467, true, (116771/1000000)⟩⟩, ⟨.polynomial 20, [10, 85, 89, 41, 23, 55, 65], ⟨456, true, (19611/125000)⟩⟩, ⟨.polynomial 21, [100, 78, 95, 91, 18, 83, 69], ⟨257, true, (27333/250000)⟩⟩]
def state12 : List Endpoint := [⟨257, true, (27333/250000)⟩, ⟨456, true, (19611/125000)⟩, ⟨467, true, (116771/1000000)⟩, ⟨356, true, (88411/500000)⟩, ⟨269, true, (1659/8000)⟩, ⟨279, true, (16277/100000)⟩, ⟨79, true, (83757/500000)⟩, ⟨457, true, (23561/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨257, true, (27333/250000)⟩, ⟨456, true, (19611/125000)⟩, ⟨467, true, (116771/1000000)⟩, ⟨356, true, (88411/500000)⟩, ⟨269, true, (1659/8000)⟩, ⟨279, true, (16277/100000)⟩, ⟨79, true, (83757/500000)⟩, ⟨457, true, (23561/250000)⟩, ⟨248, true, (159777/1000000)⟩, ⟨234, true, (2288/15625)⟩, ⟨15, true, (10551/31250)⟩, ⟨469, false, (257089/500000)⟩, ⟨14, true, (5596/15625)⟩, ⟨17, true, (9477/62500)⟩, ⟨27, true, (5953/50000)⟩, ⟨69, true, (29019/125000)⟩, ⟨67, true, (64843/500000)⟩, ⟨267, true, (55071/500000)⟩, ⟨246, true, (8357/62500)⟩, ⟨236, true, (142187/1000000)⟩, ⟨349, true, (93911/250000)⟩, ⟨26, true, (3179/31250)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨129, true, (22397/200000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 43, 51, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [64, 40, 59, 53, 26, 1, 29], ⟨56, true, (71837/500000)⟩⟩, ⟨.polynomial 46, [56, 38, 45, 18, 25, 3, 30], ⟨167, true, (98751/1000000)⟩⟩, ⟨.polynomial 24, [62, 1, 3], ⟨45, true, (196781/500000)⟩⟩, ⟨.polynomial 26, [63, 19, 5], ⟨47, true, (339457/1000000)⟩⟩, ⟨.polynomial 52, [38, 10, 47], ⟨47, false, (9044/15625)⟩⟩, ⟨.polynomial 28, [63, 11, 44], ⟨59, true, (176757/500000)⟩⟩, ⟨.polynomial 29, [25, 59, 9], ⟨235, true, (412009/1000000)⟩⟩, ⟨.polynomial 53, [25, 24, 9], ⟨247, true, (577/1600)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (577/1600)⟩, ⟨235, true, (412009/1000000)⟩, ⟨59, true, (176757/500000)⟩, ⟨47, false, (9044/15625)⟩, ⟨47, true, (339457/1000000)⟩, ⟨45, true, (196781/500000)⟩, ⟨167, true, (98751/1000000)⟩, ⟨56, true, (71837/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [59, 58, 6], ⟨137, true, (284751/1000000)⟩⟩, ⟨.polynomial 54, [16, 54, 51], ⟨145, true, (70061/250000)⟩⟩, ⟨.polynomial 48, [12, 53, 47], ⟨469, true, (302771/1000000)⟩⟩, ⟨.polynomial 34, [21], ⟨13, true, (10551/31250)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (179939/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [48, 14, 12, 73, 78, 22, 6], ⟨236, true, (73561/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [9, 16, 30, 74, 71, 58, 52], ⟨169, true, (67337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [49, 4, 30, 75, 79, 69], ⟨246, true, (26971/200000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (26971/200000)⟩, ⟨169, true, (67337/500000)⟩, ⟨236, true, (73561/500000)⟩, ⟨134, false, (179939/250000)⟩, ⟨13, true, (10551/31250)⟩, ⟨469, true, (302771/1000000)⟩, ⟨145, true, (70061/250000)⟩, ⟨137, true, (284751/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [50, 5, 31, 76, 77, 36], ⟨346, true, (143669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [50, 59, 30, 75, 14, 7], ⟨457, true, (47473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 57, 24, 76, 39, 71, 22], ⟨267, true, (55173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 20, 72, 3, 81, 31, 29], ⟨16, true, (44137/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [50, 21, 73, 4, 34, 16, 78], ⟨67, true, (132143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [51, 22, 74, 5, 47, 80, 15], ⟨69, true, (23333/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [51, 65, 27, 14, 86, 56], ⟨47, false, (577357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 69, 74, 6, 88, 87, 85], ⟨26, true, (101743/1000000)⟩⟩]
def state15 : List Endpoint := [⟨26, true, (101743/1000000)⟩, ⟨47, false, (577357/1000000)⟩, ⟨69, true, (23333/100000)⟩, ⟨67, true, (132143/1000000)⟩, ⟨16, true, (44137/250000)⟩, ⟨267, true, (55173/500000)⟩, ⟨457, true, (47473/500000)⟩, ⟨346, true, (143669/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [51, 66, 15, 49, 89, 87, 86], ⟨27, true, (119207/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [36, 62, 68, 27, 37, 5, 82], ⟨17, true, (39017/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [37, 63, 69, 28, 80, 30], ⟨279, true, (20379/125000)⟩⟩, ⟨.polynomial 38, [87, 7, 73], ⟨14, true, (90637/250000)⟩⟩, ⟨.polynomial 0, [62, 88, 6], ⟨469, false, (513/1000)⟩⟩, ⟨.polynomial 39, [87, 3, 71], ⟨15, true, (85517/250000)⟩⟩, ⟨.polynomial 40, [16, 34, 79], ⟨239, true, (447497/1000000)⟩⟩, ⟨.polynomial 41, [15, 84, 32], ⟨245, true, (384743/1000000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (384743/1000000)⟩, ⟨239, true, (447497/1000000)⟩, ⟨15, true, (85517/250000)⟩, ⟨469, false, (513/1000)⟩, ⟨14, true, (90637/250000)⟩, ⟨279, true, (20379/125000)⟩, ⟨17, true, (39017/250000)⟩, ⟨27, true, (119207/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [32, 5, 71], ⟨259, true, (91341/250000)⟩⟩, ⟨.polynomial 55, [84, 82, 18], ⟨139, true, (160337/500000)⟩⟩, ⟨.polynomial 49, [16, 79, 76], ⟨145, true, (140473/500000)⟩⟩, ⟨.polynomial 43, [91, 89, 4, 43, 63], ⟨234, true, (155211/1000000)⟩⟩, ⟨.polynomial 44, [0, 84, 4, 88, 58], ⟨248, true, (164103/1000000)⟩⟩, ⟨.polynomial 50, [34, 79, 95, 2, 70], ⟨457, true, (19009/200000)⟩⟩, ⟨.polynomial 12, [97, 75, 16, 81, 9], ⟨79, true, (10507/62500)⟩⟩, ⟨.polynomial 51, [93, 76, 43, 82, 10], ⟨279, true, (163407/1000000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (163407/1000000)⟩, ⟨79, true, (10507/62500)⟩, ⟨457, true, (19009/200000)⟩, ⟨248, true, (164103/1000000)⟩, ⟨234, true, (155211/1000000)⟩, ⟨145, true, (140473/500000)⟩, ⟨139, true, (160337/500000)⟩, ⟨259, true, (91341/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨279, true, (163407/1000000)⟩, ⟨79, true, (10507/62500)⟩, ⟨457, true, (19009/200000)⟩, ⟨248, true, (164103/1000000)⟩, ⟨234, true, (155211/1000000)⟩, ⟨139, true, (160337/500000)⟩, ⟨259, true, (91341/250000)⟩, ⟨245, true, (384743/1000000)⟩, ⟨15, true, (85517/250000)⟩, ⟨469, false, (513/1000)⟩, ⟨14, true, (90637/250000)⟩, ⟨17, true, (39017/250000)⟩, ⟨27, true, (119207/1000000)⟩, ⟨26, true, (101743/1000000)⟩, ⟨47, false, (577357/1000000)⟩, ⟨69, true, (23333/100000)⟩, ⟨67, true, (132143/1000000)⟩, ⟨267, true, (55173/500000)⟩, ⟨246, true, (26971/200000)⟩, ⟨236, true, (73561/500000)⟩, ⟨13, true, (10551/31250)⟩, ⟨469, true, (302771/1000000)⟩, ⟨45, true, (196781/500000)⟩, ⟨56, true, (71837/500000)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 24, 26, 28, 29, 37, 39, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [55, 60, 42, 65, 6, 61, 37], ⟨269, true, (831/4000)⟩⟩, ⟨.polynomial 15, [43, 63, 52, 23, 27, 62, 37], ⟨356, true, (177357/1000000)⟩⟩, ⟨.polynomial 45, [41, 24, 47, 25, 23, 61, 36], ⟨467, true, (59183/500000)⟩⟩, ⟨.polynomial 20, [10, 54, 58, 27, 21, 29, 36], ⟨456, true, (79053/500000)⟩⟩, ⟨.polynomial 56, [68, 25, 59, 64, 17, 53, 35], ⟨56, true, (144423/1000000)⟩⟩, ⟨.polynomial 21, [69, 50, 64, 61, 17, 54, 41], ⟨257, true, (27337/250000)⟩⟩, ⟨.polynomial 57, [26, 45, 11, 22, 64, 58, 44], ⟨167, true, (99567/1000000)⟩⟩, ⟨.polynomial 24, [68, 2, 3], ⟨45, true, (395529/1000000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (395529/1000000)⟩, ⟨167, true, (99567/1000000)⟩, ⟨257, true, (27337/250000)⟩, ⟨56, true, (144423/1000000)⟩, ⟨456, true, (79053/500000)⟩, ⟨467, true, (59183/500000)⟩, ⟨356, true, (177357/1000000)⟩, ⟨269, true, (831/4000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [69, 24, 5], ⟨47, true, (343509/1000000)⟩⟩, ⟨.polynomial 28, [68, 10, 50], ⟨59, true, (5533/15625)⟩⟩, ⟨.polynomial 29, [29, 65, 8], ⟨235, true, (417479/1000000)⟩⟩, ⟨.polynomial 53, [29, 28, 8], ⟨247, true, (363567/1000000)⟩⟩, ⟨.polynomial 47, [65, 64, 5], ⟨137, true, (285567/1000000)⟩⟩, ⟨.polynomial 54, [15, 60, 57], ⟨145, true, (56209/200000)⟩⟩, ⟨.polynomial 48, [11, 59, 53], ⟨469, true, (152183/500000)⟩⟩, ⟨.polynomial 34, [23], ⟨13, true, (85517/250000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (85517/250000)⟩, ⟨469, true, (152183/500000)⟩, ⟨145, true, (56209/200000)⟩, ⟨137, true, (285567/1000000)⟩, ⟨247, true, (363567/1000000)⟩, ⟨235, true, (417479/1000000)⟩, ⟨59, true, (5533/15625)⟩, ⟨47, true, (343509/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [2], ⟨134, false, (143791/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [54, 13, 12, 78, 83, 21, 6], ⟨236, true, (29951/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [32, 15, 34, 79, 76, 64, 58], ⟨169, true, (13557/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [55, 4, 34, 80, 84, 75], ⟨246, true, (3379/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [56, 5, 35, 81, 82, 44], ⟨346, true, (72103/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [56, 65, 32, 80, 13, 7], ⟨457, true, (11917/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [56, 63, 23, 81, 35, 77, 21], ⟨267, true, (110401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [55, 19, 78, 3, 86, 33, 31], ⟨16, true, (89059/500000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (89059/500000)⟩, ⟨267, true, (110401/1000000)⟩, ⟨457, true, (11917/125000)⟩, ⟨346, true, (72103/500000)⟩, ⟨246, true, (3379/25000)⟩, ⟨169, true, (13557/100000)⟩, ⟨236, true, (29951/200000)⟩, ⟨134, false, (143791/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [56, 20, 79, 4, 36, 15, 83], ⟨67, true, (132769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [57, 21, 80, 5, 53, 85, 15], ⟨69, true, (233557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [57, 71, 26, 14, 91, 62], ⟨47, false, (576747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 75, 80, 6, 93, 92, 90], ⟨26, true, (101753/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 72, 15, 55, 94, 92, 91], ⟨27, true, (59641/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [38, 68, 74, 26, 39, 5, 87], ⟨17, true, (9831/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [39, 69, 75, 27, 86, 29], ⟨279, true, (6539/40000)⟩⟩, ⟨.polynomial 38, [92, 7, 79], ⟨14, true, (182059/500000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (182059/500000)⟩, ⟨279, true, (6539/40000)⟩, ⟨17, true, (9831/62500)⟩, ⟨27, true, (59641/500000)⟩, ⟨26, true, (101753/1000000)⟩, ⟨47, false, (576747/1000000)⟩, ⟨69, true, (233557/1000000)⟩, ⟨67, true, (132769/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (182059/500000)⟩, ⟨279, true, (6539/40000)⟩, ⟨17, true, (9831/62500)⟩, ⟨27, true, (59641/500000)⟩, ⟨26, true, (101753/1000000)⟩, ⟨47, false, (576747/1000000)⟩, ⟨69, true, (233557/1000000)⟩, ⟨67, true, (132769/1000000)⟩, ⟨267, true, (110401/1000000)⟩, ⟨457, true, (11917/125000)⟩, ⟨246, true, (3379/25000)⟩, ⟨169, true, (13557/100000)⟩, ⟨236, true, (29951/200000)⟩, ⟨13, true, (85517/250000)⟩, ⟨469, true, (152183/500000)⟩, ⟨45, true, (395529/1000000)⟩, ⟨257, true, (27337/250000)⟩, ⟨56, true, (144423/1000000)⟩, ⟨456, true, (79053/500000)⟩, ⟨269, true, (831/4000)⟩, ⟨248, true, (164103/1000000)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 24, 26, 27, 28, 31, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [33, 58, 6], ⟨469, false, (512773/1000000)⟩⟩, ⟨.polynomial 39, [57, 3, 42], ⟨15, true, (5364/15625)⟩⟩, ⟨.polynomial 40, [14, 21, 50], ⟨239, true, (90101/200000)⟩⟩, ⟨.polynomial 41, [13, 55, 21], ⟨245, true, (193133/500000)⟩⟩, ⟨.polynomial 42, [20, 5, 42], ⟨259, true, (365823/1000000)⟩⟩, ⟨.polynomial 55, [55, 53, 16], ⟨139, true, (32157/100000)⟩⟩, ⟨.polynomial 49, [15, 50, 47], ⟨145, true, (35167/125000)⟩⟩, ⟨.polynomial 43, [61, 60, 4, 27, 34], ⟨234, true, (157983/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (157983/1000000)⟩, ⟨145, true, (35167/125000)⟩, ⟨139, true, (32157/100000)⟩, ⟨259, true, (365823/1000000)⟩, ⟨245, true, (193133/500000)⟩, ⟨239, true, (90101/200000)⟩, ⟨15, true, (5364/15625)⟩, ⟨469, false, (512773/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [0, 55, 4, 59, 30], ⟨248, true, (165409/1000000)⟩⟩, ⟨.polynomial 50, [24, 50, 65, 2, 41], ⟨457, true, (95377/1000000)⟩⟩, ⟨.polynomial 12, [67, 46, 16, 52, 9], ⟨79, true, (42057/250000)⟩⟩, ⟨.polynomial 51, [64, 47, 30, 53, 10], ⟨279, true, (163547/1000000)⟩⟩, ⟨.polynomial 14, [64, 69, 51, 74, 7, 70, 46], ⟨269, true, (51953/250000)⟩⟩, ⟨.polynomial 15, [52, 72, 61, 28, 36, 71, 46], ⟨356, true, (7103/40000)⟩⟩, ⟨.polynomial 45, [50, 29, 56, 31, 28, 70, 45], ⟨467, true, (118973/1000000)⟩⟩, ⟨.polynomial 20, [11, 63, 67, 36, 25, 38, 45], ⟨456, true, (158439/1000000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (158439/1000000)⟩, ⟨467, true, (118973/1000000)⟩, ⟨356, true, (7103/40000)⟩, ⟨269, true, (51953/250000)⟩, ⟨279, true, (163547/1000000)⟩, ⟨79, true, (42057/250000)⟩, ⟨457, true, (95377/1000000)⟩, ⟨248, true, (165409/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [77, 30, 68, 73, 20, 62, 44], ⟨56, true, (7237/50000)⟩⟩, ⟨.polynomial 21, [78, 59, 73, 70, 20, 63, 50], ⟨257, true, (27339/250000)⟩⟩, ⟨.polynomial 57, [31, 54, 12, 25, 73, 67, 53], ⟨167, true, (25113/250000)⟩⟩, ⟨.polynomial 24, [77, 2, 3], ⟨45, true, (396179/1000000)⟩⟩, ⟨.polynomial 26, [78, 27, 5], ⟨47, true, (172371/500000)⟩⟩, ⟨.polynomial 28, [77, 10, 59], ⟨59, true, (88557/250000)⟩⟩, ⟨.polynomial 29, [34, 74, 8], ⟨235, true, (42033/100000)⟩⟩, ⟨.polynomial 53, [33, 31, 8], ⟨247, true, (182267/500000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (182267/500000)⟩, ⟨235, true, (42033/100000)⟩, ⟨59, true, (88557/250000)⟩, ⟨47, true, (172371/500000)⟩, ⟨45, true, (396179/1000000)⟩, ⟨167, true, (25113/250000)⟩, ⟨257, true, (27339/250000)⟩, ⟨56, true, (7237/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [74, 73, 5], ⟨137, true, (71613/250000)⟩⟩, ⟨.polynomial 54, [15, 69, 66], ⟨145, true, (281377/1000000)⟩⟩, ⟨.polynomial 48, [11, 68, 62], ⟨469, true, (304973/1000000)⟩⟩, ⟨.polynomial 34, [25], ⟨13, true, (5364/15625)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (718623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 13, 12, 87, 92, 21, 6], ⟨236, true, (150749/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [35, 15, 37, 88, 85, 73, 67], ⟨169, true, (135817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [64, 4, 37, 89, 64], ⟨69, false, (441357/1000000)⟩⟩]
def state25 : List Endpoint := [⟨69, false, (441357/1000000)⟩, ⟨169, true, (135817/1000000)⟩, ⟨236, true, (150749/1000000)⟩, ⟨134, false, (718623/1000000)⟩, ⟨13, true, (5364/15625)⟩, ⟨469, true, (304973/1000000)⟩, ⟨145, true, (281377/1000000)⟩, ⟨137, true, (71613/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [65, 5, 38, 90, 94, 85], ⟨246, true, (135277/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [66, 6, 39, 91, 92, 54], ⟨346, true, (144411/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [66, 75, 36, 90, 14, 8], ⟨457, true, (3819/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 73, 24, 91, 39, 87, 22], ⟨267, true, (110411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 20, 88, 3, 96, 36, 34], ⟨16, true, (178613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [66, 21, 89, 4, 40, 16, 93], ⟨67, true, (26593/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [67, 22, 90, 5, 63, 95, 16], ⟨69, true, (116811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [67, 81, 27, 15, 101, 72], ⟨47, false, (576613/1000000)⟩⟩]
def state26 : List Endpoint := [⟨47, false, (576613/1000000)⟩, ⟨69, true, (116811/500000)⟩, ⟨67, true, (26593/200000)⟩, ⟨16, true, (178613/1000000)⟩, ⟨267, true, (110411/1000000)⟩, ⟨457, true, (3819/40000)⟩, ⟨346, true, (144411/1000000)⟩, ⟨246, true, (135277/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨47, false, (576613/1000000)⟩, ⟨69, true, (116811/500000)⟩, ⟨67, true, (26593/200000)⟩, ⟨16, true, (178613/1000000)⟩, ⟨267, true, (110411/1000000)⟩, ⟨457, true, (3819/40000)⟩, ⟨346, true, (144411/1000000)⟩, ⟨246, true, (135277/1000000)⟩, ⟨69, false, (441357/1000000)⟩, ⟨169, true, (135817/1000000)⟩, ⟨236, true, (150749/1000000)⟩, ⟨134, false, (718623/1000000)⟩, ⟨13, true, (5364/15625)⟩, ⟨469, true, (304973/1000000)⟩, ⟨137, true, (71613/250000)⟩, ⟨45, true, (396179/1000000)⟩, ⟨257, true, (27339/250000)⟩, ⟨56, true, (7237/50000)⟩, ⟨456, true, (158439/1000000)⟩, ⟨467, true, (118973/1000000)⟩, ⟨269, true, (51953/250000)⟩, ⟨248, true, (165409/1000000)⟩, ⟨469, false, (512773/1000000)⟩, ⟨14, true, (182059/500000)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 22, 23, 24, 25, 27, 31, 39, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 47, 52, 6, 65, 64, 62], ⟨26, true, (101757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 44, 15, 28, 66, 64, 63], ⟨27, true, (29841/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 40, 46, 21, 25, 5, 59], ⟨17, true, (157699/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [25, 41, 47, 22, 58, 23], ⟨279, true, (81779/500000)⟩⟩, ⟨.polynomial 38, [64, 7, 51], ⟨14, true, (364613/1000000)⟩⟩, ⟨.polynomial 0, [40, 65, 6], ⟨469, false, (128177/250000)⟩⟩, ⟨.polynomial 39, [64, 3, 49], ⟨15, true, (343699/1000000)⟩⟩, ⟨.polynomial 40, [17, 27, 57], ⟨239, true, (451561/1000000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (451561/1000000)⟩, ⟨15, true, (343699/1000000)⟩, ⟨469, false, (128177/250000)⟩, ⟨14, true, (364613/1000000)⟩, ⟨279, true, (81779/500000)⟩, ⟨17, true, (157699/1000000)⟩, ⟨27, true, (29841/250000)⟩, ⟨26, true, (101757/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [15, 62, 26], ⟨245, true, (96679/250000)⟩⟩, ⟨.polynomial 42, [25, 5, 49], ⟨259, true, (182957/500000)⟩⟩, ⟨.polynomial 55, [62, 60, 19], ⟨139, true, (321817/1000000)⟩⟩, ⟨.polynomial 49, [16, 57, 54], ⟨145, true, (11259/40000)⟩⟩, ⟨.polynomial 43, [68, 67, 4, 33, 42], ⟨234, true, (158853/1000000)⟩⟩, ⟨.polynomial 44, [0, 62, 4, 66, 38], ⟨248, true, (16581/100000)⟩⟩, ⟨.polynomial 50, [29, 57, 72, 2, 48], ⟨457, true, (95489/1000000)⟩⟩, ⟨.polynomial 58, [75, 56, 32, 28, 23], ⟨456, true, (79401/500000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (79401/500000)⟩, ⟨457, true, (95489/1000000)⟩, ⟨248, true, (16581/100000)⟩, ⟨234, true, (158853/1000000)⟩, ⟨145, true, (11259/40000)⟩, ⟨139, true, (321817/1000000)⟩, ⟨259, true, (182957/500000)⟩, ⟨245, true, (96679/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 12, [75, 54, 17, 60, 10], ⟨79, true, (168261/1000000)⟩⟩, ⟨.polynomial 51, [72, 55, 37, 61, 11], ⟨279, true, (163579/1000000)⟩⟩, ⟨.polynomial 14, [72, 77, 59, 82, 8, 78, 54], ⟨269, true, (12989/62500)⟩⟩, ⟨.polynomial 15, [60, 80, 69, 34, 45, 79, 54], ⟨356, true, (177647/1000000)⟩⟩, ⟨.polynomial 45, [58, 35, 64, 37, 33, 78, 53], ⟨467, true, (23839/200000)⟩⟩, ⟨.polynomial 56, [84, 34, 75, 80, 20, 69, 52], ⟨56, true, (144861/1000000)⟩⟩, ⟨.polynomial 21, [85, 66, 80, 77, 20, 70, 57], ⟨257, true, (54683/500000)⟩⟩, ⟨.polynomial 57, [35, 61, 12, 25, 80, 74, 60], ⟨167, true, (20141/200000)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (20141/200000)⟩, ⟨257, true, (54683/500000)⟩, ⟨56, true, (144861/1000000)⟩, ⟨467, true, (23839/200000)⟩, ⟨356, true, (177647/1000000)⟩, ⟨269, true, (12989/62500)⟩, ⟨279, true, (163579/1000000)⟩, ⟨79, true, (168261/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 24, [84, 2, 8], ⟨45, true, (396663/1000000)⟩⟩, ⟨.polynomial 26, [85, 27, 4], ⟨47, true, (8629/25000)⟩⟩, ⟨.polynomial 28, [84, 9, 66], ⟨59, true, (354261/1000000)⟩⟩, ⟨.polynomial 29, [37, 81, 7], ⟨235, true, (105349/250000)⟩⟩, ⟨.polynomial 53, [35, 32, 7], ⟨247, true, (364883/1000000)⟩⟩, ⟨.polynomial 47, [81, 80, 5], ⟨137, true, (57341/200000)⟩⟩, ⟨.polynomial 54, [15, 76, 73], ⟨145, true, (281489/1000000)⟩⟩, ⟨.polynomial 48, [10, 75, 69], ⟨469, true, (61039/200000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (61039/200000)⟩, ⟨145, true, (281489/1000000)⟩, ⟨137, true, (57341/200000)⟩, ⟨247, true, (364883/1000000)⟩, ⟨235, true, (105349/250000)⟩, ⟨59, true, (354261/1000000)⟩, ⟨47, true, (8629/25000)⟩, ⟨45, true, (396663/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨469, true, (61039/200000)⟩, ⟨145, true, (281489/1000000)⟩, ⟨137, true, (57341/200000)⟩, ⟨247, true, (364883/1000000)⟩, ⟨235, true, (105349/250000)⟩, ⟨59, true, (354261/1000000)⟩, ⟨47, true, (8629/25000)⟩, ⟨45, true, (396663/1000000)⟩, ⟨257, true, (54683/500000)⟩, ⟨56, true, (144861/1000000)⟩, ⟨467, true, (23839/200000)⟩, ⟨269, true, (12989/62500)⟩, ⟨279, true, (163579/1000000)⟩, ⟨456, true, (79401/500000)⟩, ⟨248, true, (16581/100000)⟩, ⟨234, true, (158853/1000000)⟩, ⟨15, true, (343699/1000000)⟩, ⟨469, false, (128177/250000)⟩, ⟨14, true, (364613/1000000)⟩, ⟨17, true, (157699/1000000)⟩, ⟨27, true, (29841/250000)⟩, ⟨47, false, (576613/1000000)⟩, ⟨69, true, (116811/500000)⟩, ⟨67, true, (26593/200000)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 18, 19, 25, 26, 27, 29, 30, 32, 33, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [16], ⟨13, true, (343699/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (718511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [38, 15, 11, 62, 67, 17, 6], ⟨236, true, (151087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [24, 13, 26, 63, 60, 48, 42], ⟨169, true, (13589/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [39, 4, 26, 64, 39], ⟨69, false, (88227/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [40, 5, 27, 65, 69, 60], ⟨246, true, (135319/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [41, 6, 28, 66, 67, 30], ⟨346, true, (72243/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [41, 50, 26, 65, 14, 8], ⟨457, true, (95559/1000000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (95559/1000000)⟩, ⟨346, true, (72243/500000)⟩, ⟨246, true, (135319/1000000)⟩, ⟨69, false, (88227/200000)⟩, ⟨169, true, (13589/100000)⟩, ⟨236, true, (151087/1000000)⟩, ⟨134, false, (718511/1000000)⟩, ⟨13, true, (343699/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [40, 21, 62, 2, 70, 26, 24], ⟨16, true, (89387/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 22, 63, 3, 29, 15, 67], ⟨67, true, (66527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [42, 23, 64, 4, 38, 69, 15], ⟨69, true, (58411/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [42, 55, 23, 14, 75, 46], ⟨47, false, (288291/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 59, 64, 5, 77, 76, 74], ⟨26, true, (50879/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 56, 15, 40, 78, 76, 75], ⟨27, true, (119387/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 52, 58, 24, 32, 5, 71], ⟨17, true, (78913/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [32, 53, 59, 25, 70, 26], ⟨279, true, (163581/1000000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (163581/1000000)⟩, ⟨17, true, (78913/500000)⟩, ⟨27, true, (119387/1000000)⟩, ⟨26, true, (50879/500000)⟩, ⟨47, false, (288291/500000)⟩, ⟨69, true, (58411/250000)⟩, ⟨67, true, (66527/500000)⟩, ⟨16, true, (89387/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [76, 7, 63], ⟨14, true, (182387/500000)⟩⟩, ⟨.polynomial 0, [52, 77, 6], ⟨469, false, (256343/500000)⟩⟩, ⟨.polynomial 39, [76, 3, 61], ⟨15, true, (171913/500000)⟩⟩, ⟨.polynomial 40, [16, 30, 69], ⟨239, true, (451911/1000000)⟩⟩, ⟨.polynomial 41, [14, 74, 33], ⟨245, true, (387121/1000000)⟩⟩, ⟨.polynomial 42, [29, 5, 61], ⟨259, true, (365947/1000000)⟩⟩, ⟨.polynomial 55, [74, 72, 18], ⟨139, true, (32189/100000)⟩⟩, ⟨.polynomial 49, [15, 69, 66], ⟨145, true, (281559/1000000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (281559/1000000)⟩, ⟨139, true, (32189/100000)⟩, ⟨259, true, (365947/1000000)⟩, ⟨245, true, (387121/1000000)⟩, ⟨239, true, (451911/1000000)⟩, ⟨15, true, (171913/500000)⟩, ⟨469, false, (256343/500000)⟩, ⟨14, true, (182387/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [80, 79, 4, 38, 54], ⟨234, true, (79563/500000)⟩⟩, ⟨.polynomial 44, [0, 74, 4, 78, 50], ⟨248, true, (2594/15625)⟩⟩, ⟨.polynomial 50, [33, 69, 84, 2, 60], ⟨457, true, (95569/1000000)⟩⟩, ⟨.polynomial 58, [87, 68, 36, 27, 22], ⟨456, true, (159039/1000000)⟩⟩, ⟨.polynomial 12, [87, 66, 17, 72, 10], ⟨79, true, (10517/62500)⟩⟩, ⟨.polynomial 14, [83, 88, 70, 93, 7, 89, 65], ⟨269, true, (207829/1000000)⟩⟩, ⟨.polynomial 15, [71, 91, 80, 37, 56, 90, 65], ⟨356, true, (177701/1000000)⟩⟩, ⟨.polynomial 45, [69, 38, 75, 40, 31, 89, 64], ⟨467, true, (7457/62500)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (7457/62500)⟩, ⟨356, true, (177701/1000000)⟩, ⟨269, true, (207829/1000000)⟩, ⟨79, true, (10517/62500)⟩, ⟨456, true, (159039/1000000)⟩, ⟨457, true, (95569/1000000)⟩, ⟨248, true, (2594/15625)⟩, ⟨234, true, (79563/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨467, true, (7457/62500)⟩, ⟨356, true, (177701/1000000)⟩, ⟨269, true, (207829/1000000)⟩, ⟨79, true, (10517/62500)⟩, ⟨456, true, (159039/1000000)⟩, ⟨457, true, (95569/1000000)⟩, ⟨248, true, (2594/15625)⟩, ⟨234, true, (79563/500000)⟩, ⟨139, true, (32189/100000)⟩, ⟨15, true, (171913/500000)⟩, ⟨469, false, (256343/500000)⟩, ⟨14, true, (182387/500000)⟩, ⟨17, true, (78913/500000)⟩, ⟨27, true, (119387/1000000)⟩, ⟨26, true, (50879/500000)⟩, ⟨47, false, (288291/500000)⟩, ⟨69, true, (58411/250000)⟩, ⟨67, true, (66527/500000)⟩, ⟨236, true, (151087/1000000)⟩, ⟨13, true, (343699/1000000)⟩, ⟨469, true, (61039/200000)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 17, 18, 19, 20, 21, 22, 29, 31, 32, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 56, [60, 20, 51, 56, 14, 45, 28], ⟨56, true, (28981/200000)⟩⟩, ⟨.polynomial 21, [61, 42, 56, 53, 14, 46, 33], ⟨257, true, (13671/125000)⟩⟩, ⟨.polynomial 57, [21, 37, 10, 19, 56, 50, 36], ⟨167, true, (100797/1000000)⟩⟩, ⟨.polynomial 24, [60, 2, 7], ⟨45, true, (24809/62500)⟩⟩, ⟨.polynomial 26, [61, 21, 4], ⟨47, true, (172683/500000)⟩⟩, ⟨.polynomial 28, [60, 8, 42], ⟨59, true, (11071/31250)⟩⟩, ⟨.polynomial 29, [24, 57, 7], ⟨235, true, (105447/250000)⟩⟩, ⟨.polynomial 47, [56, 55, 4], ⟨137, true, (286797/1000000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (286797/1000000)⟩, ⟨235, true, (105447/250000)⟩, ⟨59, true, (11071/31250)⟩, ⟨47, true, (172683/500000)⟩, ⟨45, true, (24809/62500)⟩, ⟨167, true, (100797/1000000)⟩, ⟨257, true, (13671/125000)⟩, ⟨56, true, (28981/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [13, 51, 48], ⟨145, true, (281569/1000000)⟩⟩, ⟨.polynomial 48, [9, 50, 44], ⟨469, true, (9541/31250)⟩⟩, ⟨.polynomial 34, [19], ⟨13, true, (171913/500000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (718431/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [45, 16, 11, 69, 74, 19, 5], ⟨236, true, (151201/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [28, 13, 30, 70, 67, 55, 49], ⟨169, true, (135921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [46, 4, 30, 71, 46], ⟨69, false, (220509/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [47, 5, 31, 72, 76, 67], ⟨246, true, (67671/500000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (67671/500000)⟩, ⟨69, false, (220509/500000)⟩, ⟨169, true, (135921/1000000)⟩, ⟨236, true, (151201/1000000)⟩, ⟨134, false, (718431/1000000)⟩, ⟨13, true, (171913/500000)⟩, ⟨469, true, (9541/31250)⟩, ⟨145, true, (281569/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [48, 6, 32, 73, 74, 37], ⟨346, true, (5781/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [48, 57, 29, 72, 13, 8], ⟨457, true, (9561/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 22, 69, 2, 77, 29, 27], ⟨16, true, (178829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [48, 23, 70, 3, 32, 14, 74], ⟨67, true, (16637/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [49, 24, 71, 4, 45, 76, 14], ⟨69, true, (116827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 65, 70, 4, 83, 82, 80], ⟨26, true, (101759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 62, 14, 46, 84, 82, 81], ⟨27, true, (23879/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 58, 64, 23, 34, 4, 77], ⟨17, true, (39467/250000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (39467/250000)⟩, ⟨27, true, (23879/200000)⟩, ⟨26, true, (101759/1000000)⟩, ⟨69, true, (116827/500000)⟩, ⟨67, true, (16637/125000)⟩, ⟨16, true, (178829/1000000)⟩, ⟨457, true, (9561/100000)⟩, ⟨346, true, (5781/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [34, 59, 65, 24, 76, 26], ⟨279, true, (163589/1000000)⟩⟩, ⟨.polynomial 38, [82, 6, 69], ⟨14, true, (364829/1000000)⟩⟩, ⟨.polynomial 0, [58, 83, 5], ⟨469, false, (128169/250000)⟩⟩, ⟨.polynomial 39, [82, 3, 67], ⟨15, true, (85967/250000)⟩⟩, ⟨.polynomial 40, [15, 30, 75], ⟨239, true, (45203/100000)⟩⟩, ⟨.polynomial 41, [13, 80, 33], ⟨245, true, (387381/1000000)⟩⟩, ⟨.polynomial 42, [28, 5, 67], ⟨259, true, (365957/1000000)⟩⟩, ⟨.polynomial 55, [80, 78, 17], ⟨139, true, (321921/1000000)⟩⟩]
def state38 : List Endpoint := [⟨139, true, (321921/1000000)⟩, ⟨259, true, (365957/1000000)⟩, ⟨245, true, (387381/1000000)⟩, ⟨239, true, (45203/100000)⟩, ⟨15, true, (85967/250000)⟩, ⟨469, false, (128169/250000)⟩, ⟨14, true, (364829/1000000)⟩, ⟨279, true, (163589/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨139, true, (321921/1000000)⟩, ⟨259, true, (365957/1000000)⟩, ⟨245, true, (387381/1000000)⟩, ⟨239, true, (45203/100000)⟩, ⟨15, true, (85967/250000)⟩, ⟨469, false, (128169/250000)⟩, ⟨14, true, (364829/1000000)⟩, ⟨17, true, (39467/250000)⟩, ⟨27, true, (23879/200000)⟩, ⟨26, true, (101759/1000000)⟩, ⟨69, true, (116827/500000)⟩, ⟨67, true, (16637/125000)⟩, ⟨457, true, (9561/100000)⟩, ⟨69, false, (220509/500000)⟩, ⟨236, true, (151201/1000000)⟩, ⟨13, true, (171913/500000)⟩, ⟨469, true, (9541/31250)⟩, ⟨45, true, (24809/62500)⟩, ⟨56, true, (28981/200000)⟩, ⟨269, true, (207829/1000000)⟩, ⟨248, true, (2594/15625)⟩, ⟨349, true, (93911/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 17, 19, 21, 22, 28, 31, 34, 38, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [12, 41, 39], ⟨145, true, (28161/100000)⟩⟩, ⟨.polynomial 43, [52, 51, 4, 21, 28], ⟨234, true, (31851/200000)⟩⟩, ⟨.polynomial 44, [0, 46, 4, 50, 24], ⟨248, true, (83067/500000)⟩⟩, ⟨.polynomial 50, [20, 42, 56, 2, 34], ⟨457, true, (19123/200000)⟩⟩, ⟨.polynomial 58, [59, 41, 22, 20, 17], ⟨456, true, (3183/20000)⟩⟩, ⟨.polynomial 12, [59, 40, 15, 45, 10], ⟨79, true, (168277/1000000)⟩⟩, ⟨.polynomial 51, [56, 41, 25, 46, 11], ⟨279, true, (20449/125000)⟩⟩, ⟨.polynomial 14, [56, 61, 44, 66, 8, 62, 40], ⟨269, true, (20783/100000)⟩⟩]
def state39 : List Endpoint := [⟨269, true, (20783/100000)⟩, ⟨279, true, (20449/125000)⟩, ⟨79, true, (168277/1000000)⟩, ⟨456, true, (3183/20000)⟩, ⟨457, true, (19123/200000)⟩, ⟨248, true, (83067/500000)⟩, ⟨234, true, (31851/200000)⟩, ⟨145, true, (28161/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [45, 64, 53, 25, 31, 63, 40], ⟨356, true, (44433/250000)⟩⟩, ⟨.polynomial 45, [44, 26, 49, 27, 25, 62, 39], ⟨467, true, (59687/500000)⟩⟩, ⟨.polynomial 56, [68, 26, 59, 64, 19, 53, 38], ⟨56, true, (4529/31250)⟩⟩, ⟨.polynomial 21, [69, 51, 64, 61, 19, 54, 43], ⟨257, true, (109369/1000000)⟩⟩, ⟨.polynomial 57, [27, 47, 12, 23, 64, 58, 46], ⟨167, true, (100833/1000000)⟩⟩, ⟨.polynomial 24, [68, 2, 8], ⟨45, true, (198539/500000)⟩⟩, ⟨.polynomial 26, [69, 25, 4], ⟨47, true, (34547/100000)⟩⟩, ⟨.polynomial 28, [68, 9, 51], ⟨59, true, (354277/1000000)⟩⟩]
def state40 : List Endpoint := [⟨59, true, (354277/1000000)⟩, ⟨47, true, (34547/100000)⟩, ⟨45, true, (198539/500000)⟩, ⟨167, true, (100833/1000000)⟩, ⟨257, true, (109369/1000000)⟩, ⟨56, true, (4529/31250)⟩, ⟨467, true, (59687/500000)⟩, ⟨356, true, (44433/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [30, 65, 7], ⟨235, true, (421933/1000000)⟩⟩, ⟨.polynomial 59, [5, 10, 53], ⟨259, true, (365961/1000000)⟩⟩, ⟨.polynomial 47, [65, 64, 5], ⟨137, true, (286833/1000000)⟩⟩, ⟨.polynomial 54, [15, 60, 58], ⟨145, true, (56323/200000)⟩⟩, ⟨.polynomial 48, [10, 60, 55], ⟨469, true, (152687/500000)⟩⟩, ⟨.polynomial 35, [1], ⟨134, false, (143677/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 17, 11, 77, 82, 20, 5], ⟨236, true, (121/800)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [55, 2, 33, 78, 55], ⟨69, false, (110239/250000)⟩⟩]
def state41 : List Endpoint := [⟨69, false, (110239/250000)⟩, ⟨236, true, (121/800)⟩, ⟨134, false, (143677/200000)⟩, ⟨469, true, (152687/500000)⟩, ⟨145, true, (56323/200000)⟩, ⟨137, true, (286833/1000000)⟩, ⟨259, true, (365961/1000000)⟩, ⟨235, true, (421933/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [56, 3, 34, 79, 83, 74], ⟨246, true, (135353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [57, 4, 35, 80, 81, 46], ⟨346, true, (72273/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [57, 65, 33, 79, 12, 6], ⟨457, true, (19127/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 63, 21, 80, 36, 76, 19], ⟨267, true, (22083/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 23, 77, 3, 85, 34, 32], ⟨16, true, (178849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [58, 24, 78, 4, 37, 14, 82], ⟨67, true, (33279/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [59, 25, 79, 5, 55, 84, 14], ⟨69, true, (233659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 73, 78, 5, 91, 90, 88], ⟨26, true, (318/3125)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (318/3125)⟩, ⟨69, true, (233659/1000000)⟩, ⟨67, true, (33279/250000)⟩, ⟨16, true, (178849/1000000)⟩, ⟨267, true, (22083/200000)⟩, ⟨457, true, (19127/200000)⟩, ⟨346, true, (72273/500000)⟩, ⟨246, true, (135353/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨26, true, (318/3125)⟩, ⟨69, true, (233659/1000000)⟩, ⟨67, true, (33279/250000)⟩, ⟨16, true, (178849/1000000)⟩, ⟨267, true, (22083/200000)⟩, ⟨457, true, (19127/200000)⟩, ⟨69, false, (110239/250000)⟩, ⟨236, true, (121/800)⟩, ⟨469, true, (152687/500000)⟩, ⟨137, true, (286833/1000000)⟩, ⟨259, true, (365961/1000000)⟩, ⟨45, true, (198539/500000)⟩, ⟨56, true, (4529/31250)⟩, ⟨467, true, (59687/500000)⟩, ⟨269, true, (20783/100000)⟩, ⟨248, true, (83067/500000)⟩, ⟨469, false, (128169/250000)⟩, ⟨14, true, (364829/1000000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 8, 9, 11, 13, 14, 18, 21, 22, 24, 29, 37, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 33, 9, 19, 51, 49, 48], ⟨27, true, (119399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [17, 30, 35, 14, 18, 4, 44], ⟨17, true, (157883/1000000)⟩⟩, ⟨.polynomial 38, [48, 5, 38], ⟨14, true, (364849/1000000)⟩⟩, ⟨.polynomial 0, [30, 49, 4], ⟨469, false, (512671/1000000)⟩⟩, ⟨.polynomial 39, [48, 2, 37], ⟨15, true, (343883/1000000)⟩⟩, ⟨.polynomial 40, [12, 19, 43], ⟨239, true, (5651/12500)⟩⟩, ⟨.polynomial 49, [11, 41, 39], ⟨145, true, (56327/200000)⟩⟩, ⟨.polynomial 43, [49, 48, 1, 22, 29], ⟨234, true, (6373/40000)⟩⟩]
def state43 : List Endpoint := [⟨234, true, (6373/40000)⟩, ⟨145, true, (56327/200000)⟩, ⟨239, true, (5651/12500)⟩, ⟨15, true, (343883/1000000)⟩, ⟨469, false, (512671/1000000)⟩, ⟨14, true, (364849/1000000)⟩, ⟨17, true, (157883/1000000)⟩, ⟨27, true, (119399/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [19, 41, 52, 1, 34], ⟨457, true, (47819/500000)⟩⟩, ⟨.polynomial 58, [55, 40, 21, 17, 15], ⟨456, true, (159209/1000000)⟩⟩, ⟨.polynomial 12, [55, 39, 11, 44, 6], ⟨79, true, (4207/25000)⟩⟩, ⟨.polynomial 14, [51, 56, 42, 61, 21, 57, 39], ⟨269, true, (207831/1000000)⟩⟩, ⟨.polynomial 15, [43, 59, 50, 23, 30, 58, 39], ⟨356, true, (177747/1000000)⟩⟩, ⟨.polynomial 45, [42, 24, 47, 25, 21, 57, 38], ⟨467, true, (23881/200000)⟩⟩, ⟨.polynomial 56, [63, 22, 54, 59, 14, 51, 37], ⟨56, true, (7247/50000)⟩⟩, ⟨.polynomial 24, [61, 0, 5], ⟨45, true, (397149/1000000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (397149/1000000)⟩, ⟨56, true, (7247/50000)⟩, ⟨467, true, (23881/200000)⟩, ⟨356, true, (177747/1000000)⟩, ⟨269, true, (207831/1000000)⟩, ⟨79, true, (4207/25000)⟩, ⟨456, true, (159209/1000000)⟩, ⟨457, true, (47819/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [62, 18, 2], ⟨47, true, (345521/1000000)⟩⟩, ⟨.polynomial 28, [61, 6, 47], ⟨59, true, (8857/25000)⟩⟩, ⟨.polynomial 29, [25, 58, 5], ⟨235, true, (421997/1000000)⟩⟩, ⟨.polynomial 54, [10, 54, 52], ⟨145, true, (140819/500000)⟩⟩, ⟨.polynomial 48, [6, 54, 49], ⟨469, true, (61081/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 11, 6, 67, 72, 13, 2], ⟨236, true, (6051/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [49, 1, 23, 68, 49], ⟨69, false, (17637/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [50, 2, 24, 69, 73, 64], ⟨246, true, (135359/1000000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (135359/1000000)⟩, ⟨69, false, (17637/40000)⟩, ⟨236, true, (6051/40000)⟩, ⟨469, true, (61081/200000)⟩, ⟨145, true, (140819/500000)⟩, ⟨235, true, (421997/1000000)⟩, ⟨59, true, (8857/25000)⟩, ⟨47, true, (345521/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [50, 57, 22, 68, 8, 4], ⟨457, true, (2989/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 15, 65, 1, 73, 22, 20], ⟨16, true, (22357/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [50, 16, 66, 2, 25, 9, 70], ⟨67, true, (66563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [51, 17, 67, 3, 47, 72, 9], ⟨69, true, (116831/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 57, 62, 14, 25, 2, 71], ⟨17, true, (2467/15625)⟩⟩, ⟨.polynomial 38, [75, 3, 65], ⟨14, true, (45607/125000)⟩⟩, ⟨.polynomial 0, [57, 76, 2], ⟨469, false, (128167/250000)⟩⟩, ⟨.polynomial 39, [75, 2, 64], ⟨15, true, (21493/62500)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (21493/62500)⟩, ⟨469, false, (128167/250000)⟩, ⟨14, true, (45607/125000)⟩, ⟨17, true, (2467/15625)⟩, ⟨69, true, (116831/500000)⟩, ⟨67, true, (66563/500000)⟩, ⟨16, true, (22357/125000)⟩, ⟨457, true, (2989/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨15, true, (21493/62500)⟩, ⟨469, false, (128167/250000)⟩, ⟨14, true, (45607/125000)⟩, ⟨69, true, (116831/500000)⟩, ⟨67, true, (66563/500000)⟩, ⟨457, true, (2989/31250)⟩, ⟨69, false, (17637/40000)⟩, ⟨236, true, (6051/40000)⟩, ⟨469, true, (61081/200000)⟩, ⟨45, true, (397149/1000000)⟩, ⟨56, true, (7247/50000)⟩, ⟨269, true, (207831/1000000)⟩, ⟨267, true, (22083/200000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 4, 5, 7, 9, 10, 11, 16, 17, 20, 36, 50, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [7, 11, 25], ⟨239, true, (226053/500000)⟩⟩, ⟨.polynomial 49, [6, 25, 23], ⟨145, true, (17603/62500)⟩⟩, ⟨.polynomial 50, [11, 24, 33, 0, 18], ⟨457, true, (1913/20000)⟩⟩, ⟨.polynomial 58, [36, 23, 13, 11, 9], ⟨456, true, (79619/500000)⟩⟩, ⟨.polynomial 12, [36, 22, 7, 27, 5], ⟨79, true, (168281/1000000)⟩⟩, ⟨.polynomial 51, [33, 23, 16, 28, 6], ⟨279, true, (32719/200000)⟩⟩, ⟨.polynomial 15, [26, 40, 31, 15, 19, 39, 23], ⟨356, true, (35551/200000)⟩⟩, ⟨.polynomial 45, [25, 16, 30, 17, 15, 38, 22], ⟨467, true, (119421/1000000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (119421/1000000)⟩, ⟨356, true, (35551/200000)⟩, ⟨279, true, (32719/200000)⟩, ⟨79, true, (168281/1000000)⟩, ⟨456, true, (79619/500000)⟩, ⟨457, true, (1913/20000)⟩, ⟨145, true, (17603/62500)⟩, ⟨239, true, (226053/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [41, 12, 0], ⟨47, true, (345547/1000000)⟩⟩, ⟨.polynomial 28, [40, 4, 28], ⟨59, true, (354281/1000000)⟩⟩, ⟨.polynomial 29, [17, 37, 3], ⟨235, true, (42203/100000)⟩⟩, ⟨.polynomial 54, [8, 35, 33], ⟨145, true, (5633/20000)⟩⟩, ⟨.polynomial 48, [4, 35, 30], ⟨469, true, (305421/1000000)⟩⟩, ⟨.polynomial 34, [13], ⟨13, true, (21493/62500)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (14367/20000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [32, 2, 18, 48, 51, 43], ⟨246, true, (67681/500000)⟩⟩]
def state48 : List Endpoint := [⟨246, true, (67681/500000)⟩, ⟨134, false, (14367/20000)⟩, ⟨13, true, (21493/62500)⟩, ⟨469, true, (305421/1000000)⟩, ⟨145, true, (5633/20000)⟩, ⟨235, true, (42203/100000)⟩, ⟨59, true, (354281/1000000)⟩, ⟨47, true, (345547/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [30, 12, 43, 0, 51, 18, 16], ⟨16, true, (178859/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [18, 35, 40, 9, 19, 0, 47], ⟨17, true, (15789/100000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (15789/100000)⟩, ⟨16, true, (178859/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-21493/62500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-354281/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-42203/100000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-226053/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((14367/20000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-15789/100000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-22083/200000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-207831/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-32719/200000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-345547/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-305421/1000000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor32 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (21493/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((21493/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨59, true, (354281/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((354281/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (42203/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((42203/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (226053/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((226053/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (14367/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((14367/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (15789/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((15789/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (22083/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((22083/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (207831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((207831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (32719/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((32719/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (345547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((345547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (305421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((305421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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

def terminalBox : Box := [((123789/1000000),(18081/62500)), ((309/2500),(84551/200000)), ((287853/500000),(874841/1000000)), ((424457/1000000),(216711/250000)), ((105979/200000),(874841/1000000)), ((258433/500000),(876211/1000000)), ((347033/1000000),(10157/15625)), ((160521/500000),(308779/500000)), ((57439/200000),(322561/500000)), ((568053/1000000),(876209/1000000)), ((743567/1000000),1), ((123791/1000000),(31657/55000)), ((309/2500),(232141/500000)), ((854947/1000000),1)]

def box0 : Box := [((31/251),(144657/500000)), ((31/251),(424389/1000000)), ((575611/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((10317/20000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(118073/250000)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(10317/20000)⟩, ⟨1,0,false,(144657/500000)⟩, ⟨1,13,true,(85467/100000)⟩, ⟨2,12,false,(118073/250000)⟩, ⟨3,1,false,(90893/200000)⟩, ⟨3,2,true,(109107/200000)⟩, ⟨4,1,false,(424389/1000000)⟩, ⟨4,2,true,(575611/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(144657/500000)), ((31/251),(424389/1000000)), ((575611/1000000),(220/251)), ((23343/55000),(867651/1000000)), ((529671/1000000),(220/251)), ((10317/20000),(220/251)), ((41417/125000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((2871/10000),(161721/250000)), ((68713/125000),(220/251)), ((148303/200000),1), ((31/251),(31657/55000)), ((31/251),(118073/250000)), ((85467/100000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(148303/200000)⟩, ⟨6,3,false,(867651/1000000)⟩, ⟨7,8,true,(52421/250000)⟩, ⟨8,6,true,(278201/1000000)⟩, ⟨9,8,true,(266699/1000000)⟩, ⟨10,6,true,(41417/125000)⟩, ⟨11,8,true,(2871/10000)⟩, ⟨12,9,true,(68713/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(144657/500000)), ((31/251),(424389/1000000)), ((575611/1000000),(35001/40000)), ((23343/55000),(867651/1000000)), ((529671/1000000),(35001/40000)), ((10317/20000),(876251/1000000)), ((344939/1000000),(327841/500000)), ((316209/1000000),(618107/1000000)), ((2871/10000),(161721/250000)), ((138861/250000),(220/251)), ((148303/200000),1), ((31/251),(31657/55000)), ((31/251),(118073/250000)), ((85467/100000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(316209/1000000)⟩, ⟨14,6,true,(344939/1000000)⟩, ⟨15,6,false,(327841/500000)⟩, ⟨16,9,true,(138861/250000)⟩, ⟨17,7,false,(618107/1000000)⟩, ⟨18,2,false,(35001/40000)⟩, ⟨19,4,false,(35001/40000)⟩, ⟨20,5,false,(876251/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((30939/250000),(144657/500000)), ((30897/250000),(424389/1000000)), ((575611/1000000),(35001/40000)), ((212219/500000),(867651/1000000)), ((529711/1000000),(35001/40000)), ((516759/1000000),(876251/1000000)), ((344939/1000000),(327841/500000)), ((316209/1000000),(618107/1000000)), ((2871/10000),(161721/250000)), ((28161/50000),(220/251)), ((148303/200000),1), ((31/251),(31657/55000)), ((123547/1000000),(118073/250000)), ((85467/100000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(123547/1000000)⟩, ⟨22,1,true,(123547/1000000)⟩, ⟨23,9,true,(28161/50000)⟩, ⟨24,3,true,(212219/500000)⟩, ⟨25,4,true,(529711/1000000)⟩, ⟨26,0,true,(30939/250000)⟩, ⟨27,1,true,(30897/250000)⟩, ⟨0,5,true,(516759/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30939/250000),(144657/500000)), ((30897/250000),(422919/1000000)), ((287847/500000),(437491/500000)), ((212219/500000),(867651/1000000)), ((529711/1000000),(35001/40000)), ((516759/1000000),(876251/1000000)), ((344939/1000000),(327841/500000)), ((316209/1000000),(618107/1000000)), ((2871/10000),(161721/250000)), ((28161/50000),(220/251)), ((743403/1000000),1), ((61881/500000),(31657/55000)), ((30897/250000),(117677/250000)), ((106863/125000),1)]
def cutGroup4 : List Cut := [⟨1,13,true,(106863/125000)⟩, ⟨2,12,false,(117677/250000)⟩, ⟨28,12,true,(30897/250000)⟩, ⟨29,11,true,(61881/500000)⟩, ⟨4,1,false,(422919/1000000)⟩, ⟨4,2,true,(287847/500000)⟩, ⟨5,2,false,(437491/500000)⟩, ⟨5,10,true,(743403/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30939/250000),(144657/500000)), ((30897/250000),(422919/1000000)), ((287847/500000),(437491/500000)), ((212219/500000),(86693/100000)), ((529711/1000000),(35001/40000)), ((516759/1000000),(438119/500000)), ((346739/1000000),(327841/500000)), ((40059/125000),(618107/1000000)), ((287183/1000000),(645301/1000000)), ((28161/50000),(438119/500000)), ((743403/1000000),1), ((61881/500000),(31657/55000)), ((30897/250000),(233503/500000)), ((106863/125000),1)]
def cutGroup5 : List Cut := [⟨6,3,false,(86693/100000)⟩, ⟨30,5,false,(438119/500000)⟩, ⟨31,12,false,(233503/500000)⟩, ⟨32,9,false,(438119/500000)⟩, ⟨11,8,true,(287183/1000000)⟩, ⟨33,8,false,(645301/1000000)⟩, ⟨13,7,true,(40059/125000)⟩, ⟨14,6,true,(346739/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123769/1000000),(144657/500000)), ((30897/250000),(422919/1000000)), ((287847/500000),(874861/1000000)), ((212219/500000),(86693/100000)), ((529711/1000000),(874861/1000000)), ((516759/1000000),(876211/1000000)), ((346739/1000000),(325619/500000)), ((40059/125000),(154407/250000)), ((287183/1000000),(645301/1000000)), ((567483/1000000),(438119/500000)), ((743403/1000000),1), ((61881/500000),(31657/55000)), ((30897/250000),(233503/500000)), ((106863/125000),1)]
def cutGroup6 : List Cut := [⟨15,6,false,(325619/500000)⟩, ⟨17,7,false,(154407/250000)⟩, ⟨34,4,false,(437491/500000)⟩, ⟨35,0,true,(123769/1000000)⟩, ⟨18,2,false,(874861/1000000)⟩, ⟨19,4,false,(874861/1000000)⟩, ⟨20,5,false,(876211/1000000)⟩, ⟨23,9,true,(567483/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123789/1000000),(18081/62500)), ((309/2500),(422919/1000000)), ((287847/500000),(874861/1000000)), ((424457/1000000),(86693/100000)), ((529881/1000000),(874861/1000000)), ((258433/500000),(876211/1000000)), ((346739/1000000),(325619/500000)), ((40059/125000),(154407/250000)), ((287183/1000000),(645301/1000000)), ((567483/1000000),(438119/500000)), ((743403/1000000),1), ((61881/500000),(31657/55000)), ((309/2500),(233503/500000)), ((854947/1000000),1)]
def cutGroup7 : List Cut := [⟨24,3,true,(424457/1000000)⟩, ⟨25,4,true,(529881/1000000)⟩, ⟨26,0,true,(123789/1000000)⟩, ⟨27,1,true,(309/2500)⟩, ⟨0,5,true,(258433/500000)⟩, ⟨1,0,false,(18081/62500)⟩, ⟨1,13,true,(854947/1000000)⟩, ⟨28,12,true,(309/2500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123789/1000000),(18081/62500)), ((309/2500),(84551/200000)), ((287853/500000),(874861/1000000)), ((424457/1000000),(216711/250000)), ((529881/1000000),(874861/1000000)), ((258433/500000),(876211/1000000)), ((346739/1000000),(325619/500000)), ((40059/125000),(154407/250000)), ((57439/200000),(645301/1000000)), ((567483/1000000),(876209/1000000)), ((743567/1000000),1), ((123791/1000000),(31657/55000)), ((309/2500),(232141/500000)), ((854947/1000000),1)]
def cutGroup8 : List Cut := [⟨29,11,true,(123791/1000000)⟩, ⟨4,1,false,(84551/200000)⟩, ⟨4,2,true,(287853/500000)⟩, ⟨5,10,true,(743567/1000000)⟩, ⟨6,3,false,(216711/250000)⟩, ⟨31,12,false,(232141/500000)⟩, ⟨32,9,false,(876209/1000000)⟩, ⟨11,8,true,(57439/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123789/1000000),(18081/62500)), ((309/2500),(84551/200000)), ((287853/500000),(874841/1000000)), ((424457/1000000),(216711/250000)), ((529881/1000000),(874841/1000000)), ((258433/500000),(876211/1000000)), ((347033/1000000),(10157/15625)), ((160521/500000),(308779/500000)), ((57439/200000),(322561/500000)), ((568053/1000000),(876209/1000000)), ((743567/1000000),1), ((123791/1000000),(31657/55000)), ((309/2500),(232141/500000)), ((854947/1000000),1)]
def cutGroup9 : List Cut := [⟨33,8,false,(322561/500000)⟩, ⟨13,7,true,(160521/500000)⟩, ⟨14,6,true,(347033/1000000)⟩, ⟨15,6,false,(10157/15625)⟩, ⟨17,7,false,(308779/500000)⟩, ⟨18,2,false,(874841/1000000)⟩, ⟨19,4,false,(874841/1000000)⟩, ⟨23,9,true,(568053/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨25,4,true,(105979/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-29667905361/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-121783221081/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6121973839/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-248437492841/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-5720429079/125000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-8671707671/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-24273616571/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-571950865961/11000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((232285999/12500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((23561992953/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((74512263891/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((331318505953/500000000000))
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

def seeds : List Endpoint := [⟨469, false, (141321836663/250000000000)⟩, ⟨456, false, (6631663979/15625000000)⟩, ⟨139, false, (331318505953/500000000000)⟩, ⟨359, false, (751241/1000000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨237, false, (658244125369/1000000000000)⟩, ⟨235, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨14, false, (376211/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨37, false, (369053436239/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (16860278301/100000000000)⟩, ⟨134, true, (436022818031/1000000000000)⟩, ⟨345, true, (125159/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (180702830103/500000000000)⟩, ⟨36, true, (29667905361/250000000000)⟩, ⟨35, true, (35153316309/62500000000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (141321836663/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((141321836663/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (6631663979/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((6631663979/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (331318505953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((331318505953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (751241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((751241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874841/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874841/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (2191/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((2191/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (2191/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((2191/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (751241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((751241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (658244125369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((658244125369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (751241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((751241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (658245627851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((658245627851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (329124807451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((329124807451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (65550659/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((65550659/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376211/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376211/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (824018311949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((824018311949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (369053436239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((369053436239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (16860278301/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-16860278301/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (436022818031/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-436022818031/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125159/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125159/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (95559926641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-95559926641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (180702830103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-180702830103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (29667905361/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-29667905361/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (35153316309/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-35153316309/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (37110671451/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-37110671451/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (34778970351/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-34778970351/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (12574341/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-12574341/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 7 0 3 1 9
def clause : Clause := [[(-1,[13, 679]), (-1,[139, 67]), (-1,[19, 367]), (1,[39, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 58, 24], ⟨69, false, (467049/1000000)⟩⟩, ⟨.polynomial 1, [7, 51, 25], ⟨269, false, (1261/2500)⟩⟩, ⟨.polynomial 2, [43, 34, 25], ⟨349, true, (177301/500000)⟩⟩, ⟨.polynomial 3, [72, 57, 70, 60, 17], ⟨29, true, (13209/125000)⟩⟩, ⟨.polynomial 4, [43, 37, 42, 41, 6], ⟨356, true, (68279/500000)⟩⟩, ⟨.polynomial 5, [74, 29, 63, 52, 18], ⟨246, true, (65221/500000)⟩⟩, ⟨.polynomial 6, [69, 28, 61, 45, 18], ⟨357, true, (44379/250000)⟩⟩, ⟨.polynomial 7, [1, 28, 53, 31, 8], ⟨269, true, (146881/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (146881/1000000)⟩, ⟨357, true, (44379/250000)⟩, ⟨246, true, (65221/500000)⟩, ⟨356, true, (68279/500000)⟩, ⟨29, true, (13209/125000)⟩, ⟨349, true, (177301/500000)⟩, ⟨269, false, (1261/2500)⟩, ⟨69, false, (467049/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [2, 29, 54, 32, 6], ⟨456, true, (123593/1000000)⟩⟩, ⟨.polynomial 8, [5, 34, 63, 56, 22], ⟨129, true, (5603/50000)⟩⟩, ⟨.polynomial 9, [6, 34, 67, 2, 16], ⟨69, true, (149951/1000000)⟩⟩, ⟨.polynomial 10, [68, 29, 0, 34, 11], ⟨79, true, (27769/200000)⟩⟩, ⟨.polynomial 11, [65, 70, 7, 81, 58, 76, 27], ⟨236, true, (109473/1000000)⟩⟩, ⟨.polynomial 12, [59, 70, 34, 82, 58, 71, 28], ⟨269, true, (196223/1000000)⟩⟩, ⟨.polynomial 13, [35, 78, 47, 74, 52, 72, 27], ⟨356, true, (20071/125000)⟩⟩, ⟨.polynomial 14, [38, 78, 47, 75, 12, 70, 26], ⟨347, true, (21123/125000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (21123/125000)⟩, ⟨356, true, (20071/125000)⟩, ⟨269, true, (196223/1000000)⟩, ⟨236, true, (109473/1000000)⟩, ⟨79, true, (27769/200000)⟩, ⟨69, true, (149951/1000000)⟩, ⟨129, true, (5603/50000)⟩, ⟨456, true, (123593/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [7, 83, 62, 75, 10, 72, 23], ⟨16, true, (53503/500000)⟩⟩, ⟨.polynomial 16, [75, 62, 41, 85, 74, 63, 24], ⟨69, true, (201457/1000000)⟩⟩, ⟨.polynomial 16, [76, 63, 42, 86, 75, 64, 17], ⟨245, true, (2381/8000)⟩⟩, ⟨.polynomial 17, [75, 51, 41, 80, 74, 54, 22], ⟨17, true, (113817/1000000)⟩⟩, ⟨.polynomial 18, [1, 53, 66, 17, 14, 58, 28], ⟨456, true, (64593/500000)⟩⟩, ⟨.polynomial 19, [15, 53, 65, 18, 70, 54, 29], ⟨467, true, (11823/125000)⟩⟩, ⟨.polynomial 20, [90, 45, 77, 69, 87, 50, 35], ⟨257, true, (21301/200000)⟩⟩, ⟨.polynomial 21, [92, 44, 80, 69, 19, 2, 29], ⟨56, true, (140459/1000000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (140459/1000000)⟩, ⟨257, true, (21301/200000)⟩, ⟨467, true, (11823/125000)⟩, ⟨456, true, (64593/500000)⟩, ⟨17, true, (113817/1000000)⟩, ⟨245, true, (2381/8000)⟩, ⟨69, true, (201457/1000000)⟩, ⟨16, true, (53503/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [93, 42, 81, 68, 20, 2, 30], ⟨67, true, (6383/62500)⟩⟩, ⟨.polynomial 23, [87, 0, 59], ⟨37, true, (313799/1000000)⟩⟩, ⟨.polynomial 24, [84, 2, 5], ⟨45, true, (72529/200000)⟩⟩, ⟨.polynomial 25, [85, 10, 54], ⟨14, true, (146503/500000)⟩⟩, ⟨.polynomial 26, [83, 8, 50], ⟨15, true, (299817/1000000)⟩⟩, ⟨.polynomial 27, [84, 17, 49], ⟨59, true, (64969/200000)⟩⟩, ⟨.polynomial 28, [17, 76, 15], ⟨235, true, (363041/1000000)⟩⟩, ⟨.polynomial 29, [25, 77, 10], ⟨245, true, (88157/250000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (88157/250000)⟩, ⟨235, true, (363041/1000000)⟩, ⟨59, true, (64969/200000)⟩, ⟨15, true, (299817/1000000)⟩, ⟨14, true, (146503/500000)⟩, ⟨45, true, (72529/200000)⟩, ⟨37, true, (313799/1000000)⟩, ⟨67, true, (6383/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [16, 64, 55], ⟨349, true, (44373/125000)⟩⟩, ⟨.polynomial 31, [26, 65, 53], ⟨359, true, (90879/250000)⟩⟩, ⟨.polynomial 32, [12, 57, 52], ⟨469, true, (35073/125000)⟩⟩, ⟨.polynomial 33, [4, 42], ⟨234, true, (59087/500000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (299817/1000000)⟩⟩, ⟨.polynomial 35, [68], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 36, [77], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [56, 73, 14, 101, 12, 82, 69], ⟨456, true, (4107/31250)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (4107/31250)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (299817/1000000)⟩, ⟨234, true, (59087/500000)⟩, ⟨469, true, (35073/125000)⟩, ⟨359, true, (90879/250000)⟩, ⟨349, true, (44373/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (4107/31250)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (299817/1000000)⟩, ⟨234, true, (59087/500000)⟩, ⟨469, true, (35073/125000)⟩, ⟨359, true, (90879/250000)⟩, ⟨349, true, (44373/125000)⟩, ⟨245, true, (88157/250000)⟩, ⟨235, true, (363041/1000000)⟩, ⟨59, true, (64969/200000)⟩, ⟨15, true, (299817/1000000)⟩, ⟨14, true, (146503/500000)⟩, ⟨37, true, (313799/1000000)⟩, ⟨56, true, (140459/1000000)⟩, ⟨257, true, (21301/200000)⟩, ⟨467, true, (11823/125000)⟩, ⟨17, true, (113817/1000000)⟩, ⟨69, true, (201457/1000000)⟩, ⟨356, true, (20071/125000)⟩, ⟨269, true, (196223/1000000)⟩, ⟨79, true, (27769/200000)⟩, ⟨129, true, (5603/50000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨359, false, (751241/1000000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨237, false, (658244125369/1000000000000)⟩, ⟨235, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (436022818031/1000000000000)⟩, ⟨345, true, (125159/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (35153316309/62500000000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 25, 26, 28, 30, 33, 36, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 80, 82, 83, 86, 87, 88, 91, 92, 94, 95, 97, 98, 103, 104, 105, 106, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [36, 0, 14, 67, 69, 68], ⟨36, true, (136243/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [37, 1, 15, 68, 76, 5, 10], ⟨236, true, (134521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [38, 2, 16, 69, 37, 49], ⟨469, false, (4341/8000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [38, 8, 21, 70, 77, 63], ⟨246, true, (65373/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [39, 9, 22, 71, 73, 11], ⟨346, true, (138627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 47, 22, 70, 74, 63, 62], ⟨347, true, (193341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [39, 46, 27, 71, 77, 65, 26], ⟨267, true, (107583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [39, 26, 66, 5, 77, 20, 72], ⟨67, true, (120333/1000000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (120333/1000000)⟩, ⟨267, true, (107583/1000000)⟩, ⟨347, true, (193341/1000000)⟩, ⟨346, true, (138627/1000000)⟩, ⟨246, true, (65373/500000)⟩, ⟨469, false, (4341/8000)⟩, ⟨236, true, (134521/1000000)⟩, ⟨36, true, (136243/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [39, 61, 1, 6, 16, 66, 57], ⟨456, true, (134937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [38, 0, 68, 5, 81, 21, 20], ⟨16, true, (79573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [39, 1, 69, 6, 34, 76, 20], ⟨69, true, (113249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 57, 66, 6, 86, 85, 83], ⟨26, true, (25441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 54, 66, 35, 87, 85, 84], ⟨27, true, (59399/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 53, 64, 36, 16, 24, 77], ⟨17, true, (28841/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [11, 52, 57, 30, 74, 34], ⟨279, true, (76287/500000)⟩⟩, ⟨.polynomial 37, [14, 7, 68], ⟨37, true, (43697/125000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (43697/125000)⟩, ⟨279, true, (76287/500000)⟩, ⟨17, true, (28841/200000)⟩, ⟨27, true, (59399/500000)⟩, ⟨26, true, (25441/250000)⟩, ⟨69, true, (113249/500000)⟩, ⟨16, true, (79573/500000)⟩, ⟨456, true, (134937/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [83, 30, 7], ⟨45, true, (92099/250000)⟩⟩, ⟨.polynomial 39, [84, 7, 63], ⟨14, true, (172573/500000)⟩⟩, ⟨.polynomial 0, [53, 85, 7], ⟨469, false, (519551/1000000)⟩⟩, ⟨.polynomial 40, [84, 5, 61], ⟨15, true, (66041/200000)⟩⟩, ⟨.polynomial 41, [18, 40, 72], ⟨239, true, (6621/15625)⟩⟩, ⟨.polynomial 42, [17, 80, 12], ⟨245, true, (358683/1000000)⟩⟩, ⟨.polynomial 43, [18, 15, 38], ⟨247, true, (332913/1000000)⟩⟩, ⟨.polynomial 44, [38, 8, 63], ⟨259, true, (352079/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (352079/1000000)⟩, ⟨247, true, (332913/1000000)⟩, ⟨245, true, (358683/1000000)⟩, ⟨239, true, (6621/15625)⟩, ⟨15, true, (66041/200000)⟩, ⟨469, false, (519551/1000000)⟩, ⟨14, true, (172573/500000)⟩, ⟨45, true, (92099/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (352079/1000000)⟩, ⟨247, true, (332913/1000000)⟩, ⟨245, true, (358683/1000000)⟩, ⟨239, true, (6621/15625)⟩, ⟨15, true, (66041/200000)⟩, ⟨469, false, (519551/1000000)⟩, ⟨14, true, (172573/500000)⟩, ⟨45, true, (92099/250000)⟩, ⟨37, true, (43697/125000)⟩, ⟨17, true, (28841/200000)⟩, ⟨27, true, (59399/500000)⟩, ⟨26, true, (25441/250000)⟩, ⟨69, true, (113249/500000)⟩, ⟨267, true, (107583/1000000)⟩, ⟨347, true, (193341/1000000)⟩, ⟨246, true, (65373/500000)⟩, ⟨236, true, (134521/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨129, true, (5603/50000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨235, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (35153316309/62500000000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 18, 20, 22, 25, 30, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [14, 45, 38], ⟨349, true, (379341/1000000)⟩⟩, ⟨.polynomial 45, [55, 52, 4, 53, 24], ⟨234, true, (11861/100000)⟩⟩, ⟨.polynomial 46, [0, 45, 4, 51, 19], ⟨248, true, (145059/1000000)⟩⟩, ⟨.polynomial 10, [60, 36, 15, 41, 8], ⟨79, true, (164769/1000000)⟩⟩, ⟨.polynomial 12, [54, 61, 40, 67, 4, 62, 35], ⟨269, true, (206073/1000000)⟩⟩, ⟨.polynomial 13, [41, 65, 51, 12, 23, 63, 35], ⟨356, true, (35969/200000)⟩⟩, ⟨.polynomial 18, [8, 52, 56, 5, 21, 24, 32], ⟨456, true, (15463/100000)⟩⟩, ⟨.polynomial 19, [22, 52, 20, 6, 8, 53, 33], ⟨467, true, (111723/1000000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (111723/1000000)⟩, ⟨456, true, (15463/100000)⟩, ⟨356, true, (35969/200000)⟩, ⟨269, true, (206073/1000000)⟩, ⟨79, true, (164769/1000000)⟩, ⟨248, true, (145059/1000000)⟩, ⟨234, true, (11861/100000)⟩, ⟨349, true, (379341/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [70, 46, 64, 59, 18, 50, 38], ⟨257, true, (27341/250000)⟩⟩, ⟨.polynomial 21, [72, 45, 66, 59, 30, 2, 33], ⟨56, true, (143527/1000000)⟩⟩, ⟨.polynomial 47, [63, 43, 49, 23, 29, 2, 34], ⟨167, true, (24809/250000)⟩⟩, ⟨.polynomial 24, [69, 1, 4], ⟨45, true, (391157/1000000)⟩⟩, ⟨.polynomial 27, [68, 8, 47], ⟨59, true, (350769/1000000)⟩⟩, ⟨.polynomial 28, [29, 63, 7], ⟨235, true, (203683/500000)⟩⟩, ⟨.polynomial 48, [62, 61, 3], ⟨137, true, (71309/250000)⟩⟩, ⟨.polynomial 32, [7, 53, 48], ⟨469, true, (297723/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (297723/1000000)⟩, ⟨137, true, (71309/250000)⟩, ⟨235, true, (203683/500000)⟩, ⟨59, true, (350769/1000000)⟩, ⟨45, true, (391157/1000000)⟩, ⟨167, true, (24809/250000)⟩, ⟨56, true, (143527/1000000)⟩, ⟨257, true, (27341/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 33, [2, 41], ⟨234, true, (132603/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [48, 10, 7, 75, 77, 76], ⟨36, true, (34391/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 11, 8, 76, 82, 1, 4], ⟨236, true, (17951/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [49, 3, 31, 77, 82, 70], ⟨246, true, (134033/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [49, 57, 29, 76, 8, 64], ⟨457, true, (47341/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 56, 17, 77, 32, 71, 16], ⟨267, true, (110213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [49, 16, 72, 3, 32, 30, 78], ⟨67, true, (65469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [48, 16, 73, 3, 84, 29, 27], ⟨16, true, (86531/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (86531/500000)⟩, ⟨67, true, (65469/500000)⟩, ⟨267, true, (110213/1000000)⟩, ⟨457, true, (47341/500000)⟩, ⟨246, true, (134033/1000000)⟩, ⟨236, true, (17951/125000)⟩, ⟨36, true, (34391/250000)⟩, ⟨234, true, (132603/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [49, 17, 74, 4, 45, 81, 11], ⟨69, true, (116289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [47, 62, 10, 45, 89, 87, 86], ⟨27, true, (191/1600)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 59, 64, 18, 32, 2, 81], ⟨17, true, (30493/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [32, 60, 65, 19, 78, 22], ⟨279, true, (161113/1000000)⟩⟩, ⟨.polynomial 37, [10, 5, 75], ⟨37, true, (180751/500000)⟩⟩, ⟨.polynomial 39, [87, 5, 70], ⟨14, true, (179531/500000)⟩⟩, ⟨.polynomial 0, [60, 88, 5], ⟨469, false, (513471/1000000)⟩⟩, ⟨.polynomial 40, [87, 4, 68], ⟨15, true, (67693/200000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (67693/200000)⟩, ⟨469, false, (513471/1000000)⟩, ⟨14, true, (179531/500000)⟩, ⟨37, true, (180751/500000)⟩, ⟨279, true, (161113/1000000)⟩, ⟨17, true, (30493/200000)⟩, ⟨27, true, (191/1600)⟩, ⟨69, true, (116289/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨15, true, (67693/200000)⟩, ⟨469, false, (513471/1000000)⟩, ⟨14, true, (179531/500000)⟩, ⟨37, true, (180751/500000)⟩, ⟨279, true, (161113/1000000)⟩, ⟨17, true, (30493/200000)⟩, ⟨27, true, (191/1600)⟩, ⟨69, true, (116289/500000)⟩, ⟨267, true, (110213/1000000)⟩, ⟨457, true, (47341/500000)⟩, ⟨246, true, (134033/1000000)⟩, ⟨236, true, (17951/125000)⟩, ⟨469, true, (297723/1000000)⟩, ⟨45, true, (391157/1000000)⟩, ⟨56, true, (143527/1000000)⟩, ⟨257, true, (27341/250000)⟩, ⟨456, true, (15463/100000)⟩, ⟨269, true, (206073/1000000)⟩, ⟨248, true, (145059/1000000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨26, true, (25441/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨129, true, (5603/50000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨235, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 20, 22, 23, 25, 27, 29, 31, 43, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 41, [11, 17, 48], ⟨239, true, (442681/1000000)⟩⟩, ⟨.polynomial 42, [11, 53, 17], ⟨245, true, (381663/1000000)⟩⟩, ⟨.polynomial 44, [17, 6, 41], ⟨259, true, (363477/1000000)⟩⟩, ⟨.polynomial 49, [12, 47, 44], ⟨145, true, (140341/500000)⟩⟩, ⟨.polynomial 45, [59, 57, 3, 22, 31], ⟨234, true, (29383/200000)⟩⟩, ⟨.polynomial 46, [0, 52, 3, 56, 26], ⟨248, true, (80323/500000)⟩⟩, ⟨.polynomial 50, [19, 47, 63, 2, 39], ⟨457, true, (94919/1000000)⟩⟩, ⟨.polynomial 10, [65, 44, 14, 49, 8], ⟨79, true, (83911/500000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (83911/500000)⟩, ⟨457, true, (94919/1000000)⟩, ⟨248, true, (80323/500000)⟩, ⟨234, true, (29383/200000)⟩, ⟨145, true, (140341/500000)⟩, ⟨259, true, (363477/1000000)⟩, ⟨245, true, (381663/1000000)⟩, ⟨239, true, (442681/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [60, 66, 48, 71, 5, 67, 43], ⟨269, true, (207609/1000000)⟩⟩, ⟨.polynomial 13, [49, 69, 57, 22, 31, 68, 43], ⟨356, true, (5699/31250)⟩⟩, ⟨.polynomial 51, [47, 23, 52, 24, 22, 67, 42], ⟨467, true, (58803/500000)⟩⟩, ⟨.polynomial 18, [9, 59, 63, 30, 21, 33, 41], ⟨456, true, (31813/200000)⟩⟩, ⟨.polynomial 20, [74, 54, 69, 65, 18, 58, 46], ⟨257, true, (27357/250000)⟩⟩, ⟨.polynomial 21, [76, 53, 71, 65, 38, 1, 41], ⟨56, true, (72031/500000)⟩⟩, ⟨.polynomial 47, [68, 51, 57, 22, 37, 3, 42], ⟨167, true, (4033/40000)⟩⟩, ⟨.polynomial 24, [74, 1, 3], ⟨45, true, (396127/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (396127/1000000)⟩, ⟨167, true, (4033/40000)⟩, ⟨56, true, (72031/500000)⟩, ⟨257, true, (27357/250000)⟩, ⟨456, true, (31813/200000)⟩, ⟨467, true, (58803/500000)⟩, ⟨356, true, (5699/31250)⟩, ⟨269, true, (207609/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [73, 8, 55], ⟨59, true, (176911/500000)⟩⟩, ⟨.polynomial 28, [28, 69, 7], ⟨235, true, (13093/31250)⟩⟩, ⟨.polynomial 48, [68, 67, 3], ⟨137, true, (11473/40000)⟩⟩, ⟨.polynomial 52, [12, 63, 60], ⟨145, true, (280919/1000000)⟩⟩, ⟨.polynomial 32, [9, 62, 57], ⟨469, true, (151803/500000)⟩⟩, ⟨.polynomial 35, [1], ⟨134, false, (719081/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [57, 10, 8, 81, 86, 17, 4], ⟨236, true, (4631/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [57, 2, 30, 82, 86, 76], ⟨246, true, (67581/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (67581/500000)⟩, ⟨236, true, (4631/31250)⟩, ⟨134, false, (719081/1000000)⟩, ⟨469, true, (151803/500000)⟩, ⟨145, true, (280919/1000000)⟩, ⟨137, true, (11473/40000)⟩, ⟨235, true, (13093/31250)⟩, ⟨59, true, (176911/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [58, 3, 31, 83, 84, 43], ⟨346, true, (4671/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [58, 66, 30, 82, 9, 5], ⟨457, true, (19131/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 65, 18, 83, 46, 78, 17], ⟨267, true, (11043/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 17, 79, 4, 33, 30, 84], ⟨67, true, (132641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 16, 80, 4, 89, 30, 28], ⟨16, true, (176943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [58, 17, 81, 5, 54, 87, 12], ⟨69, true, (233577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 75, 80, 5, 94, 93, 91], ⟨26, true, (25447/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 72, 12, 55, 95, 93, 92], ⟨27, true, (59761/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (59761/500000)⟩, ⟨26, true, (25447/250000)⟩, ⟨69, true, (233577/1000000)⟩, ⟨16, true, (176943/1000000)⟩, ⟨67, true, (132641/1000000)⟩, ⟨267, true, (11043/100000)⟩, ⟨457, true, (19131/200000)⟩, ⟨346, true, (4671/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨27, true, (59761/500000)⟩, ⟨26, true, (25447/250000)⟩, ⟨69, true, (233577/1000000)⟩, ⟨16, true, (176943/1000000)⟩, ⟨67, true, (132641/1000000)⟩, ⟨267, true, (11043/100000)⟩, ⟨457, true, (19131/200000)⟩, ⟨246, true, (67581/500000)⟩, ⟨236, true, (4631/31250)⟩, ⟨469, true, (151803/500000)⟩, ⟨45, true, (396127/1000000)⟩, ⟨56, true, (72031/500000)⟩, ⟨257, true, (27357/250000)⟩, ⟨456, true, (31813/200000)⟩, ⟨467, true, (58803/500000)⟩, ⟨269, true, (207609/1000000)⟩, ⟨248, true, (80323/500000)⟩, ⟨469, false, (513471/1000000)⟩, ⟨14, true, (179531/500000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨129, true, (5603/50000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 16, 18, 19, 20, 21, 23, 26, 33, 34, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [17, 35, 40, 14, 18, 3, 54], ⟨17, true, (19549/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [18, 36, 41, 15, 52, 16], ⟨279, true, (163299/1000000)⟩⟩, ⟨.polynomial 39, [59, 5, 45], ⟨14, true, (362943/1000000)⟩⟩, ⟨.polynomial 0, [35, 60, 5], ⟨469, false, (64059/125000)⟩⟩, ⟨.polynomial 40, [59, 3, 43], ⟨15, true, (42799/125000)⟩⟩, ⟨.polynomial 41, [13, 20, 51], ⟨239, true, (448801/1000000)⟩⟩, ⟨.polynomial 42, [13, 56, 19], ⟨245, true, (387227/1000000)⟩⟩, ⟨.polynomial 44, [19, 5, 44], ⟨259, true, (365727/1000000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (365727/1000000)⟩, ⟨245, true, (387227/1000000)⟩, ⟨239, true, (448801/1000000)⟩, ⟨15, true, (42799/125000)⟩, ⟨469, false, (64059/125000)⟩, ⟨14, true, (362943/1000000)⟩, ⟨279, true, (163299/1000000)⟩, ⟨17, true, (19549/125000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [14, 50, 47], ⟨145, true, (56331/200000)⟩⟩, ⟨.polynomial 45, [62, 60, 3, 25, 35], ⟨234, true, (15591/100000)⟩⟩, ⟨.polynomial 46, [0, 55, 3, 59, 30], ⟨248, true, (165071/1000000)⟩⟩, ⟨.polynomial 50, [21, 50, 66, 2, 42], ⟨457, true, (95759/1000000)⟩⟩, ⟨.polynomial 10, [68, 47, 14, 52, 8], ⟨79, true, (16833/100000)⟩⟩, ⟨.polynomial 53, [64, 48, 28, 53, 9], ⟨279, true, (163617/1000000)⟩⟩, ⟨.polynomial 12, [64, 70, 52, 75, 6, 71, 47], ⟨269, true, (207913/1000000)⟩⟩, ⟨.polynomial 13, [53, 73, 61, 25, 36, 72, 47], ⟨356, true, (91459/500000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (91459/500000)⟩, ⟨269, true, (207913/1000000)⟩, ⟨279, true, (163617/1000000)⟩, ⟨79, true, (16833/100000)⟩, ⟨457, true, (95759/1000000)⟩, ⟨248, true, (165071/1000000)⟩, ⟨234, true, (15591/100000)⟩, ⟨145, true, (56331/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [51, 26, 56, 27, 25, 71, 46], ⟨467, true, (23843/200000)⟩⟩, ⟨.polynomial 18, [10, 63, 67, 36, 24, 38, 46], ⟨456, true, (1603/10000)⟩⟩, ⟨.polynomial 54, [78, 27, 68, 74, 19, 62, 45], ⟨56, true, (144687/1000000)⟩⟩, ⟨.polynomial 20, [79, 59, 74, 70, 19, 63, 51], ⟨257, true, (21889/200000)⟩⟩, ⟨.polynomial 47, [72, 55, 61, 25, 42, 3, 47], ⟨167, true, (1011/10000)⟩⟩, ⟨.polynomial 24, [78, 2, 3], ⟨45, true, (397987/1000000)⟩⟩, ⟨.polynomial 55, [79, 26, 5], ⟨47, true, (43107/125000)⟩⟩, ⟨.polynomial 27, [78, 10, 60], ⟨59, true, (35433/100000)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (35433/100000)⟩, ⟨47, true, (43107/125000)⟩, ⟨45, true, (397987/1000000)⟩, ⟨167, true, (1011/10000)⟩, ⟨257, true, (21889/200000)⟩, ⟨56, true, (144687/1000000)⟩, ⟨456, true, (1603/10000)⟩, ⟨467, true, (23843/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [32, 74, 8], ⟨235, true, (42411/100000)⟩⟩, ⟨.polynomial 56, [32, 30, 8], ⟨247, true, (364807/1000000)⟩⟩, ⟨.polynomial 48, [74, 73, 5], ⟨137, true, (2871/10000)⟩⟩, ⟨.polynomial 52, [15, 69, 66], ⟨145, true, (281759/1000000)⟩⟩, ⟨.polynomial 32, [11, 68, 63], ⟨469, true, (61043/200000)⟩⟩, ⟨.polynomial 35, [1], ⟨134, false, (718241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 12, 11, 87, 92, 20, 5], ⟨236, true, (150819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [63, 2, 33, 88, 92, 82], ⟨246, true, (135471/1000000)⟩⟩]
def state19 : List Endpoint := [⟨246, true, (135471/1000000)⟩, ⟨236, true, (150819/1000000)⟩, ⟨134, false, (718241/1000000)⟩, ⟨469, true, (61043/200000)⟩, ⟨145, true, (281759/1000000)⟩, ⟨137, true, (2871/10000)⟩, ⟨247, true, (364807/1000000)⟩, ⟨235, true, (42411/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [64, 3, 34, 89, 90, 51], ⟨346, true, (75021/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [64, 72, 32, 88, 11, 5], ⟨457, true, (96037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 71, 21, 89, 35, 84, 19], ⟨267, true, (110477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 17, 85, 3, 94, 32, 30], ⟨16, true, (178347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [64, 18, 86, 4, 36, 13, 91], ⟨67, true, (133107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [65, 19, 87, 5, 61, 93, 13], ⟨69, true, (58447/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [65, 78, 24, 12, 99, 70], ⟨47, false, (576289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 82, 87, 6, 101, 100, 98], ⟨26, true, (50899/500000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (50899/500000)⟩, ⟨47, false, (576289/1000000)⟩, ⟨69, true, (58447/250000)⟩, ⟨67, true, (133107/1000000)⟩, ⟨16, true, (178347/1000000)⟩, ⟨267, true, (110477/1000000)⟩, ⟨457, true, (96037/1000000)⟩, ⟨346, true, (75021/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨26, true, (50899/500000)⟩, ⟨47, false, (576289/1000000)⟩, ⟨69, true, (58447/250000)⟩, ⟨67, true, (133107/1000000)⟩, ⟨16, true, (178347/1000000)⟩, ⟨267, true, (110477/1000000)⟩, ⟨457, true, (96037/1000000)⟩, ⟨246, true, (135471/1000000)⟩, ⟨236, true, (150819/1000000)⟩, ⟨469, true, (61043/200000)⟩, ⟨137, true, (2871/10000)⟩, ⟨45, true, (397987/1000000)⟩, ⟨257, true, (21889/200000)⟩, ⟨56, true, (144687/1000000)⟩, ⟨456, true, (1603/10000)⟩, ⟨467, true, (23843/200000)⟩, ⟨269, true, (207913/1000000)⟩, ⟨248, true, (165071/1000000)⟩, ⟨469, false, (64059/125000)⟩, ⟨14, true, (362943/1000000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨129, true, (5603/50000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (95559926641/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 18, 20, 21, 22, 23, 25, 29, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [26, 40, 10, 24, 63, 61, 60], ⟨27, true, (119547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 37, 42, 16, 20, 5, 56], ⟨17, true, (6299/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [20, 38, 43, 17, 54, 18], ⟨279, true, (163673/1000000)⟩⟩, ⟨.polynomial 39, [61, 7, 47], ⟨14, true, (364347/1000000)⟩⟩, ⟨.polynomial 0, [37, 62, 6], ⟨469, false, (512261/1000000)⟩⟩, ⟨.polynomial 40, [61, 3, 45], ⟨15, true, (13739/40000)⟩⟩, ⟨.polynomial 41, [14, 22, 53], ⟨239, true, (112933/250000)⟩⟩, ⟨.polynomial 42, [14, 58, 21], ⟨245, true, (388771/1000000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (388771/1000000)⟩, ⟨239, true, (112933/250000)⟩, ⟨15, true, (13739/40000)⟩, ⟨469, false, (512261/1000000)⟩, ⟨14, true, (364347/1000000)⟩, ⟨279, true, (163673/1000000)⟩, ⟨17, true, (6299/40000)⟩, ⟨27, true, (119547/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [20, 5, 46], ⟨259, true, (183059/500000)⟩⟩, ⟨.polynomial 49, [15, 52, 49], ⟨145, true, (282037/1000000)⟩⟩, ⟨.polynomial 45, [64, 62, 3, 27, 37], ⟨234, true, (19841/125000)⟩⟩, ⟨.polynomial 46, [0, 57, 3, 61, 32], ⟨248, true, (41599/250000)⟩⟩, ⟨.polynomial 50, [23, 52, 68, 2, 44], ⟨457, true, (24019/250000)⟩⟩, ⟨.polynomial 10, [70, 49, 15, 54, 8], ⟨79, true, (84219/500000)⟩⟩, ⟨.polynomial 53, [66, 50, 30, 55, 9], ⟨279, true, (8187/50000)⟩⟩, ⟨.polynomial 12, [66, 72, 54, 77, 6, 73, 49], ⟨269, true, (41593/200000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (41593/200000)⟩, ⟨279, true, (8187/50000)⟩, ⟨79, true, (84219/500000)⟩, ⟨457, true, (24019/250000)⟩, ⟨248, true, (41599/250000)⟩, ⟨234, true, (19841/125000)⟩, ⟨145, true, (282037/1000000)⟩, ⟨259, true, (183059/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [55, 75, 63, 27, 38, 74, 49], ⟨356, true, (293/1600)⟩⟩, ⟨.polynomial 51, [53, 28, 58, 30, 26, 73, 48], ⟨467, true, (119793/1000000)⟩⟩, ⟨.polynomial 18, [10, 65, 69, 38, 25, 40, 48], ⟨456, true, (160641/1000000)⟩⟩, ⟨.polynomial 54, [80, 28, 70, 76, 19, 64, 47], ⟨56, true, (145007/1000000)⟩⟩, ⟨.polynomial 20, [81, 61, 76, 72, 19, 65, 53], ⟨257, true, (109447/1000000)⟩⟩, ⟨.polynomial 47, [74, 57, 63, 26, 44, 3, 49], ⟨167, true, (101189/1000000)⟩⟩, ⟨.polynomial 24, [80, 2, 3], ⟨45, true, (49831/125000)⟩⟩, ⟨.polynomial 55, [81, 26, 5], ⟨47, true, (3459/10000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (3459/10000)⟩, ⟨45, true, (49831/125000)⟩, ⟨167, true, (101189/1000000)⟩, ⟨257, true, (109447/1000000)⟩, ⟨56, true, (145007/1000000)⟩, ⟨456, true, (160641/1000000)⟩, ⟨467, true, (119793/1000000)⟩, ⟨356, true, (293/1600)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [80, 10, 62], ⟨59, true, (177219/500000)⟩⟩, ⟨.polynomial 28, [33, 76, 8], ⟨235, true, (6671/15625)⟩⟩, ⟨.polynomial 56, [33, 31, 8], ⟨247, true, (365741/1000000)⟩⟩, ⟨.polynomial 48, [76, 75, 5], ⟨137, true, (287189/1000000)⟩⟩, ⟨.polynomial 52, [15, 71, 68], ⟨145, true, (70519/250000)⟩⟩, ⟨.polynomial 32, [11, 70, 65], ⟨469, true, (305793/1000000)⟩⟩, ⟨.polynomial 34, [24], ⟨13, true, (13739/40000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (179481/250000)⟩⟩]
def state24 : List Endpoint := [⟨134, false, (179481/250000)⟩, ⟨13, true, (13739/40000)⟩, ⟨469, true, (305793/1000000)⟩, ⟨145, true, (70519/250000)⟩, ⟨137, true, (287189/1000000)⟩, ⟨247, true, (365741/1000000)⟩, ⟨235, true, (6671/15625)⟩, ⟨59, true, (177219/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 13, 12, 90, 95, 21, 6], ⟨236, true, (75911/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [34, 15, 36, 91, 88, 75, 70], ⟨169, true, (3399/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [67, 4, 36, 92, 96, 86], ⟨246, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [68, 5, 37, 93, 94, 55], ⟨346, true, (75123/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [68, 76, 34, 92, 13, 7], ⟨457, true, (3847/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 18, 88, 2, 97, 33, 31], ⟨16, true, (178789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [67, 19, 89, 3, 37, 14, 94], ⟨67, true, (133267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [68, 20, 90, 4, 64, 96, 14], ⟨69, true, (233849/1000000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (233849/1000000)⟩, ⟨67, true, (133267/1000000)⟩, ⟨16, true, (178789/1000000)⟩, ⟨457, true, (3847/40000)⟩, ⟨346, true, (75123/500000)⟩, ⟨246, true, (135581/1000000)⟩, ⟨169, true, (3399/25000)⟩, ⟨236, true, (75911/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨69, true, (233849/1000000)⟩, ⟨67, true, (133267/1000000)⟩, ⟨16, true, (178789/1000000)⟩, ⟨457, true, (3847/40000)⟩, ⟨346, true, (75123/500000)⟩, ⟨246, true, (135581/1000000)⟩, ⟨169, true, (3399/25000)⟩, ⟨236, true, (75911/500000)⟩, ⟨134, false, (179481/250000)⟩, ⟨13, true, (13739/40000)⟩, ⟨469, true, (305793/1000000)⟩, ⟨137, true, (287189/1000000)⟩, ⟨247, true, (365741/1000000)⟩, ⟨45, true, (49831/125000)⟩, ⟨257, true, (109447/1000000)⟩, ⟨56, true, (145007/1000000)⟩, ⟨456, true, (160641/1000000)⟩, ⟨467, true, (119793/1000000)⟩, ⟨269, true, (41593/200000)⟩, ⟨279, true, (8187/50000)⟩, ⟨248, true, (41599/250000)⟩, ⟨469, false, (512261/1000000)⟩, ⟨14, true, (364347/1000000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 20, 21, 22, 24, 25, 28, 35, 36, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [30, 43, 19, 12, 63, 35], ⟨47, false, (576171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 47, 52, 5, 65, 64, 62], ⟨26, true, (50901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 44, 13, 28, 66, 64, 63], ⟨27, true, (23911/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 41, 46, 20, 25, 5, 59], ⟨17, true, (157837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [25, 42, 47, 21, 58, 22], ⟨279, true, (131/800)⟩⟩, ⟨.polynomial 39, [64, 7, 51], ⟨14, true, (364789/1000000)⟩⟩, ⟨.polynomial 0, [41, 65, 6], ⟨469, false, (2561/5000)⟩⟩, ⟨.polynomial 40, [64, 3, 49], ⟨15, true, (343837/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (343837/1000000)⟩, ⟨469, false, (2561/5000)⟩, ⟨14, true, (364789/1000000)⟩, ⟨279, true, (131/800)⟩, ⟨17, true, (157837/1000000)⟩, ⟨27, true, (23911/200000)⟩, ⟨26, true, (50901/500000)⟩, ⟨47, false, (576171/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [15, 26, 57], ⟨239, true, (452787/1000000)⟩⟩, ⟨.polynomial 42, [14, 62, 25], ⟨245, true, (194611/500000)⟩⟩, ⟨.polynomial 44, [24, 5, 50], ⟨259, true, (366197/1000000)⟩⟩, ⟨.polynomial 57, [62, 60, 17], ⟨139, true, (8049/25000)⟩⟩, ⟨.polynomial 49, [15, 57, 54], ⟨145, true, (11287/40000)⟩⟩, ⟨.polynomial 45, [68, 67, 4, 33, 42], ⟨234, true, (159611/1000000)⟩⟩, ⟨.polynomial 46, [0, 62, 4, 66, 38], ⟨248, true, (83401/500000)⟩⟩, ⟨.polynomial 50, [28, 57, 72, 2, 49], ⟨457, true, (96189/1000000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (96189/1000000)⟩, ⟨248, true, (83401/500000)⟩, ⟨234, true, (159611/1000000)⟩, ⟨145, true, (11287/40000)⟩, ⟨139, true, (8049/25000)⟩, ⟨259, true, (366197/1000000)⟩, ⟨245, true, (194611/500000)⟩, ⟨239, true, (452787/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 10, [74, 54, 16, 59, 9], ⟨79, true, (168469/1000000)⟩⟩, ⟨.polynomial 12, [70, 75, 58, 80, 6, 76, 53], ⟨269, true, (25997/125000)⟩⟩, ⟨.polynomial 13, [59, 78, 67, 31, 43, 77, 53], ⟨356, true, (91599/500000)⟩⟩, ⟨.polynomial 51, [57, 32, 62, 34, 29, 76, 52], ⟨467, true, (120013/1000000)⟩⟩, ⟨.polynomial 18, [10, 69, 73, 43, 25, 45, 52], ⟨456, true, (643/4000)⟩⟩, ⟨.polynomial 54, [83, 31, 74, 79, 19, 68, 51], ⟨56, true, (72561/500000)⟩⟩, ⟨.polynomial 20, [84, 65, 79, 76, 19, 69, 57], ⟨257, true, (13681/125000)⟩⟩, ⟨.polynomial 58, [32, 61, 11, 24, 79, 73, 60], ⟨167, true, (101331/1000000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (101331/1000000)⟩, ⟨257, true, (13681/125000)⟩, ⟨56, true, (72561/500000)⟩, ⟨456, true, (643/4000)⟩, ⟨467, true, (120013/1000000)⟩, ⟨356, true, (91599/500000)⟩, ⟨269, true, (25997/125000)⟩, ⟨79, true, (168469/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [83, 2, 3], ⟨45, true, (49859/125000)⟩⟩, ⟨.polynomial 55, [84, 26, 5], ⟨47, true, (8657/25000)⟩⟩, ⟨.polynomial 27, [83, 9, 66], ⟨59, true, (354469/1000000)⟩⟩, ⟨.polynomial 28, [34, 80, 8], ⟨235, true, (21401/50000)⟩⟩, ⟨.polynomial 48, [79, 78, 4], ⟨137, true, (287331/1000000)⟩⟩, ⟨.polynomial 52, [13, 74, 71], ⟨145, true, (282189/1000000)⟩⟩, ⟨.polynomial 32, [10, 73, 68], ⟨469, true, (306013/1000000)⟩⟩, ⟨.polynomial 34, [23], ⟨13, true, (343837/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (343837/1000000)⟩, ⟨469, true, (306013/1000000)⟩, ⟨145, true, (282189/1000000)⟩, ⟨137, true, (287331/1000000)⟩, ⟨235, true, (21401/50000)⟩, ⟨59, true, (354469/1000000)⟩, ⟨47, true, (8657/25000)⟩, ⟨45, true, (49859/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (343837/1000000)⟩, ⟨469, true, (306013/1000000)⟩, ⟨145, true, (282189/1000000)⟩, ⟨137, true, (287331/1000000)⟩, ⟨235, true, (21401/50000)⟩, ⟨59, true, (354469/1000000)⟩, ⟨47, true, (8657/25000)⟩, ⟨45, true, (49859/125000)⟩, ⟨257, true, (13681/125000)⟩, ⟨56, true, (72561/500000)⟩, ⟨456, true, (643/4000)⟩, ⟨467, true, (120013/1000000)⟩, ⟨269, true, (25997/125000)⟩, ⟨248, true, (83401/500000)⟩, ⟨234, true, (159611/1000000)⟩, ⟨15, true, (343837/1000000)⟩, ⟨469, false, (2561/5000)⟩, ⟨14, true, (364789/1000000)⟩, ⟨17, true, (157837/1000000)⟩, ⟨27, true, (23911/200000)⟩, ⟨47, false, (576171/1000000)⟩, ⟨69, true, (233849/1000000)⟩, ⟨67, true, (133267/1000000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (824018311949/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 24, 25, 26, 28, 29, 31, 32, 33, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [2], ⟨134, false, (717811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [37, 11, 10, 60, 65, 15, 5], ⟨236, true, (38041/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [22, 13, 24, 61, 58, 46, 41], ⟨169, true, (136021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [38, 4, 24, 62, 66, 57], ⟨246, true, (16953/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [39, 5, 25, 63, 64, 27], ⟨346, true, (37581/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [39, 47, 23, 62, 12, 7], ⟨457, true, (48111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [37, 16, 59, 2, 67, 23, 21], ⟨16, true, (22367/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [38, 17, 60, 3, 26, 13, 64], ⟨67, true, (33331/250000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (33331/250000)⟩, ⟨16, true, (22367/125000)⟩, ⟨457, true, (48111/500000)⟩, ⟨346, true, (37581/250000)⟩, ⟨246, true, (16953/125000)⟩, ⟨169, true, (136021/1000000)⟩, ⟨236, true, (38041/250000)⟩, ⟨134, false, (717811/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [39, 18, 61, 4, 35, 66, 13], ⟨69, true, (233871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 55, 60, 4, 73, 72, 70], ⟨26, true, (101803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 52, 13, 36, 74, 72, 71], ⟨27, true, (7473/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 49, 54, 22, 28, 4, 67], ⟨17, true, (2468/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [28, 50, 55, 23, 66, 24], ⟨279, true, (163771/1000000)⟩⟩, ⟨.polynomial 39, [72, 6, 59], ⟨14, true, (45617/125000)⟩⟩, ⟨.polynomial 0, [49, 73, 5], ⟨469, false, (256089/500000)⟩⟩, ⟨.polynomial 40, [72, 3, 57], ⟨15, true, (21497/62500)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (21497/62500)⟩, ⟨469, false, (256089/500000)⟩, ⟨14, true, (45617/125000)⟩, ⟨279, true, (163771/1000000)⟩, ⟨17, true, (2468/15625)⟩, ⟨27, true, (7473/62500)⟩, ⟨26, true, (101803/1000000)⟩, ⟨69, true, (233871/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [14, 28, 65], ⟨239, true, (22657/50000)⟩⟩, ⟨.polynomial 42, [13, 70, 27], ⟨245, true, (194687/500000)⟩⟩, ⟨.polynomial 44, [26, 5, 58], ⟨259, true, (366219/1000000)⟩⟩, ⟨.polynomial 57, [70, 68, 16], ⟨139, true, (322021/1000000)⟩⟩, ⟨.polynomial 49, [14, 65, 62], ⟨145, true, (141111/500000)⟩⟩, ⟨.polynomial 45, [76, 75, 4, 34, 50], ⟨234, true, (9993/62500)⟩⟩, ⟨.polynomial 46, [0, 70, 4, 74, 46], ⟨248, true, (41733/250000)⟩⟩, ⟨.polynomial 50, [30, 65, 80, 2, 57], ⟨457, true, (96227/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (96227/1000000)⟩, ⟨248, true, (41733/250000)⟩, ⟨234, true, (9993/62500)⟩, ⟨145, true, (141111/500000)⟩, ⟨139, true, (322021/1000000)⟩, ⟨259, true, (366219/1000000)⟩, ⟨245, true, (194687/500000)⟩, ⟨239, true, (22657/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [82, 62, 15, 67, 9], ⟨79, true, (1053/6250)⟩⟩, ⟨.polynomial 12, [78, 83, 66, 88, 6, 84, 61], ⟨269, true, (207979/1000000)⟩⟩, ⟨.polynomial 13, [67, 86, 75, 33, 51, 85, 61], ⟨356, true, (183223/1000000)⟩⟩, ⟨.polynomial 51, [65, 34, 70, 36, 28, 84, 60], ⟨467, true, (30023/250000)⟩⟩, ⟨.polynomial 18, [10, 77, 81, 51, 24, 53, 60], ⟨456, true, (160789/1000000)⟩⟩, ⟨.polynomial 54, [91, 30, 82, 87, 19, 76, 59], ⟨56, true, (72583/500000)⟩⟩, ⟨.polynomial 20, [92, 73, 87, 84, 19, 77, 65], ⟨257, true, (2189/20000)⟩⟩, ⟨.polynomial 58, [31, 69, 11, 23, 87, 81, 68], ⟨167, true, (25351/250000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (25351/250000)⟩, ⟨257, true, (2189/20000)⟩, ⟨56, true, (72583/500000)⟩, ⟨456, true, (160789/1000000)⟩, ⟨467, true, (30023/250000)⟩, ⟨356, true, (183223/1000000)⟩, ⟨269, true, (207979/1000000)⟩, ⟨79, true, (1053/6250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨167, true, (25351/250000)⟩, ⟨257, true, (2189/20000)⟩, ⟨56, true, (72583/500000)⟩, ⟨456, true, (160789/1000000)⟩, ⟨467, true, (30023/250000)⟩, ⟨356, true, (183223/1000000)⟩, ⟨269, true, (207979/1000000)⟩, ⟨79, true, (1053/6250)⟩, ⟨457, true, (96227/1000000)⟩, ⟨248, true, (41733/250000)⟩, ⟨234, true, (9993/62500)⟩, ⟨15, true, (21497/62500)⟩, ⟨469, false, (256089/500000)⟩, ⟨14, true, (45617/125000)⟩, ⟨17, true, (2468/15625)⟩, ⟨69, true, (233871/1000000)⟩, ⟨236, true, (38041/250000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (90879/250000)⟩, ⟨357, true, (44379/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨135, false, (874841/1000000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 20, 23, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [50, 2, 3], ⟨45, true, (79791/200000)⟩⟩, ⟨.polynomial 27, [49, 8, 33], ⟨59, true, (4431/12500)⟩⟩, ⟨.polynomial 28, [18, 46, 7], ⟨235, true, (428387/1000000)⟩⟩, ⟨.polynomial 48, [45, 44, 3], ⟨137, true, (71851/250000)⟩⟩, ⟨.polynomial 52, [12, 40, 38], ⟨145, true, (282227/1000000)⟩⟩, ⟨.polynomial 32, [9, 40, 36], ⟨469, true, (76523/250000)⟩⟩, ⟨.polynomial 35, [1], ⟨134, false, (717773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [37, 10, 9, 57, 62, 17, 4], ⟨236, true, (38069/250000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (38069/250000)⟩, ⟨134, false, (717773/1000000)⟩, ⟨469, true, (76523/250000)⟩, ⟨145, true, (282227/1000000)⟩, ⟨137, true, (71851/250000)⟩, ⟨235, true, (428387/1000000)⟩, ⟨59, true, (4431/12500)⟩, ⟨45, true, (79791/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [37, 2, 23, 58, 62, 53], ⟨246, true, (135639/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [38, 3, 24, 59, 60, 26], ⟨346, true, (9397/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [38, 44, 24, 58, 9, 5], ⟨457, true, (96239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [36, 14, 55, 2, 63, 24, 22], ⟨16, true, (178983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [37, 15, 56, 3, 33, 61, 10], ⟨69, true, (116939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [6, 50, 55, 3, 68, 67, 65], ⟨26, true, (25451/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 48, 10, 34, 69, 67, 66], ⟨27, true, (4783/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 46, 50, 19, 28, 3, 62], ⟨17, true, (15799/100000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (15799/100000)⟩, ⟨27, true, (4783/40000)⟩, ⟨26, true, (25451/250000)⟩, ⟨69, true, (116939/500000)⟩, ⟨16, true, (178983/1000000)⟩, ⟨457, true, (96239/1000000)⟩, ⟨346, true, (9397/62500)⟩, ⟨246, true, (135639/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [28, 47, 51, 20, 61, 22], ⟨279, true, (163779/1000000)⟩⟩, ⟨.polynomial 39, [67, 5, 54], ⟨14, true, (364983/1000000)⟩⟩, ⟨.polynomial 0, [47, 68, 5], ⟨469, false, (512171/1000000)⟩⟩, ⟨.polynomial 40, [67, 3, 53], ⟨15, true, (34399/100000)⟩⟩, ⟨.polynomial 41, [12, 26, 60], ⟨239, true, (90651/200000)⟩⟩, ⟨.polynomial 42, [12, 65, 24], ⟨245, true, (97357/250000)⟩⟩, ⟨.polynomial 44, [23, 5, 54], ⟨259, true, (366229/1000000)⟩⟩, ⟨.polynomial 49, [12, 59, 57], ⟨145, true, (282239/1000000)⟩⟩]
def state36 : List Endpoint := [⟨145, true, (282239/1000000)⟩, ⟨259, true, (366229/1000000)⟩, ⟨245, true, (97357/250000)⟩, ⟨239, true, (90651/200000)⟩, ⟨15, true, (34399/100000)⟩, ⟨469, false, (512171/1000000)⟩, ⟨14, true, (364983/1000000)⟩, ⟨279, true, (163779/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [70, 69, 3, 33, 47], ⟨234, true, (79989/500000)⟩⟩, ⟨.polynomial 46, [0, 64, 3, 68, 43], ⟨248, true, (2609/15625)⟩⟩, ⟨.polynomial 50, [25, 60, 74, 2, 54], ⟨457, true, (96241/1000000)⟩⟩, ⟨.polynomial 10, [76, 58, 14, 62, 8], ⟨79, true, (42121/250000)⟩⟩, ⟨.polynomial 53, [73, 59, 34, 63, 9], ⟨279, true, (163781/1000000)⟩⟩, ⟨.polynomial 12, [73, 78, 62, 83, 6, 79, 59], ⟨269, true, (10399/50000)⟩⟩, ⟨.polynomial 13, [63, 81, 70, 29, 49, 80, 59], ⟨356, true, (2863/15625)⟩⟩, ⟨.polynomial 51, [62, 30, 66, 33, 25, 79, 58], ⟨467, true, (60061/500000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (60061/500000)⟩, ⟨356, true, (2863/15625)⟩, ⟨269, true, (10399/50000)⟩, ⟨279, true, (163781/1000000)⟩, ⟨79, true, (42121/250000)⟩, ⟨457, true, (96241/1000000)⟩, ⟨248, true, (2609/15625)⟩, ⟨234, true, (79989/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨467, true, (60061/500000)⟩, ⟨356, true, (2863/15625)⟩, ⟨269, true, (10399/50000)⟩, ⟨279, true, (163781/1000000)⟩, ⟨79, true, (42121/250000)⟩, ⟨457, true, (96241/1000000)⟩, ⟨248, true, (2609/15625)⟩, ⟨234, true, (79989/500000)⟩, ⟨245, true, (97357/250000)⟩, ⟨15, true, (34399/100000)⟩, ⟨469, false, (512171/1000000)⟩, ⟨14, true, (364983/1000000)⟩, ⟨17, true, (15799/100000)⟩, ⟨27, true, (4783/40000)⟩, ⟨26, true, (25451/250000)⟩, ⟨69, true, (116939/500000)⟩, ⟨246, true, (135639/1000000)⟩, ⟨236, true, (38069/250000)⟩, ⟨469, true, (76523/250000)⟩, ⟨349, true, (379341/1000000)⟩, ⟨359, true, (90879/250000)⟩, ⟨29, true, (13209/125000)⟩, ⟨289, false, (2191/2500)⟩, ⟨249, false, (2191/2500)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751241/1000000)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (37110671451/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (34778970351/200000000000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 16, 17, 18, 19, 23, 24, 26, 49, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 18, [8, 38, 40, 19, 16, 20, 25], ⟨456, true, (160803/1000000)⟩⟩, ⟨.polynomial 54, [50, 19, 41, 46, 15, 38, 24], ⟨56, true, (72591/500000)⟩⟩, ⟨.polynomial 20, [51, 36, 46, 43, 15, 39, 30], ⟨257, true, (109451/1000000)⟩⟩, ⟨.polynomial 24, [49, 1, 2], ⟨45, true, (79797/200000)⟩⟩, ⟨.polynomial 27, [48, 8, 35], ⟨59, true, (88621/250000)⟩⟩, ⟨.polynomial 28, [22, 45, 6], ⟨235, true, (107127/250000)⟩⟩, ⟨.polynomial 59, [3, 9, 37], ⟨259, true, (45779/125000)⟩⟩, ⟨.polynomial 52, [12, 42, 40], ⟨145, true, (282241/1000000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (282241/1000000)⟩, ⟨259, true, (45779/125000)⟩, ⟨235, true, (107127/250000)⟩, ⟨59, true, (88621/250000)⟩, ⟨45, true, (79797/200000)⟩, ⟨257, true, (109451/1000000)⟩, ⟨56, true, (72591/500000)⟩, ⟨456, true, (160803/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [8, 42, 38], ⟨469, true, (153061/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [38, 8, 7, 55, 60, 16, 3], ⟨236, true, (152313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [38, 1, 25, 56, 60, 51], ⟨246, true, (27129/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [38, 44, 23, 55, 7, 3], ⟨457, true, (48123/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [36, 11, 52, 1, 60, 23, 21], ⟨16, true, (178999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [37, 12, 53, 2, 34, 58, 8], ⟨69, true, (233881/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 44, 48, 14, 25, 1, 57], ⟨17, true, (79001/500000)⟩⟩, ⟨.polynomial 39, [61, 2, 51], ⟨14, true, (364999/1000000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (364999/1000000)⟩, ⟨17, true, (79001/500000)⟩, ⟨69, true, (233881/1000000)⟩, ⟨16, true, (178999/1000000)⟩, ⟨457, true, (48123/500000)⟩, ⟨246, true, (27129/200000)⟩, ⟨236, true, (152313/1000000)⟩, ⟨469, true, (153061/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [44, 62, 2], ⟨469, false, (64021/125000)⟩⟩, ⟨.polynomial 40, [61, 2, 50], ⟨15, true, (172001/500000)⟩⟩, ⟨.polynomial 41, [8, 20, 56], ⟨239, true, (453293/1000000)⟩⟩, ⟨.polynomial 42, [8, 59, 18], ⟨245, true, (48681/125000)⟩⟩, ⟨.polynomial 49, [8, 55, 53], ⟨145, true, (141123/500000)⟩⟩, ⟨.polynomial 45, [63, 62, 2, 27, 43], ⟨234, true, (20001/125000)⟩⟩, ⟨.polynomial 53, [63, 52, 24, 56, 5], ⟨279, true, (81891/500000)⟩⟩, ⟨.polynomial 12, [63, 68, 55, 73, 16, 69, 52], ⟨269, true, (207981/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (207981/1000000)⟩, ⟨279, true, (81891/500000)⟩, ⟨234, true, (20001/125000)⟩, ⟨145, true, (141123/500000)⟩, ⟨245, true, (48681/125000)⟩, ⟨239, true, (453293/1000000)⟩, ⟨15, true, (172001/500000)⟩, ⟨469, false, (64021/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [56, 71, 62, 20, 44, 70, 52], ⟨356, true, (36647/200000)⟩⟩, ⟨.polynomial 51, [55, 21, 59, 23, 16, 69, 51], ⟨467, true, (30033/250000)⟩⟩, ⟨.polynomial 18, [6, 64, 66, 45, 15, 46, 51], ⟨456, true, (160809/1000000)⟩⟩, ⟨.polynomial 54, [76, 18, 67, 72, 41, 64, 50], ⟨56, true, (36297/250000)⟩⟩, ⟨.polynomial 24, [74, 0, 1], ⟨45, true, (398997/1000000)⟩⟩, ⟨.polynomial 28, [19, 69, 4], ⟨235, true, (107137/250000)⟩⟩, ⟨.polynomial 32, [4, 64, 60], ⟨469, true, (76533/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 4, 3, 77, 82, 9, 1], ⟨236, true, (6093/40000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (6093/40000)⟩, ⟨469, true, (76533/250000)⟩, ⟨235, true, (107137/250000)⟩, ⟨45, true, (398997/1000000)⟩, ⟨56, true, (36297/250000)⟩, ⟨456, true, (160809/1000000)⟩, ⟨467, true, (30033/250000)⟩, ⟨356, true, (36647/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨236, true, (6093/40000)⟩, ⟨469, true, (76533/250000)⟩, ⟨45, true, (398997/1000000)⟩, ⟨56, true, (36297/250000)⟩, ⟨456, true, (160809/1000000)⟩, ⟨467, true, (30033/250000)⟩, ⟨269, true, (207981/1000000)⟩, ⟨279, true, (81891/500000)⟩, ⟨145, true, (141123/500000)⟩, ⟨15, true, (172001/500000)⟩, ⟨469, false, (64021/125000)⟩, ⟨14, true, (364999/1000000)⟩, ⟨17, true, (79001/500000)⟩, ⟨69, true, (233881/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (658245627851/1000000000000)⟩, ⟨15, false, (329124807451/500000000000)⟩, ⟨49, false, (65550659/78125000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (12574341/78125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 3, 4, 5, 6, 8, 9, 11, 14, 15, 16, 17, 18, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [17, 1, 13, 32, 34, 27], ⟨246, true, (135647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [17, 22, 13, 31, 3, 9], ⟨457, true, (12031/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [16, 6, 28, 1, 35, 13, 11], ⟨16, true, (35801/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 21, 25, 8, 14, 0, 32], ⟨17, true, (79003/500000)⟩⟩, ⟨.polynomial 40, [34, 0, 25], ⟨15, true, (172003/500000)⟩⟩, ⟨.polynomial 41, [5, 11, 29], ⟨239, true, (226653/500000)⟩⟩, ⟨.polynomial 49, [4, 29, 27], ⟨145, true, (35281/125000)⟩⟩, ⟨.polynomial 51, [25, 9, 29, 10, 8, 37, 22], ⟨467, true, (15017/125000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (15017/125000)⟩, ⟨145, true, (35281/125000)⟩, ⟨239, true, (226653/500000)⟩, ⟨15, true, (172003/500000)⟩, ⟨17, true, (79003/500000)⟩, ⟨16, true, (35801/200000)⟩, ⟨457, true, (12031/125000)⟩, ⟨246, true, (135647/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [0, 30, 26], ⟨469, true, (38267/125000)⟩⟩, ⟨.polynomial 34, [4], ⟨13, true, (172003/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (89719/125000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (89719/125000)⟩, ⟨13, true, (172003/500000)⟩, ⟨469, true, (38267/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-172003/500000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-226653/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((89719/125000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-81891/500000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-38267/125000),[])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor17 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (172003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((172003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (226653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((226653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (89719/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((89719/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (81891/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((81891/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (38267/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((38267/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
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
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((15481/125000),(18081/62500)), ((6181/50000),(210591/500000)), ((288463/500000),(109311/125000)), ((106117/250000),(432401/500000)), ((264971/500000),(109311/125000)), ((517227/1000000),(876153/1000000)), ((347129/1000000),(324737/500000)), ((80299/250000),(616207/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((745051/1000000),1), ((2477/20000),(31657/55000)), ((6181/50000),(231739/500000)), ((855007/1000000),1)]

def box0 : Box := [((123789/1000000),(18081/62500)), ((309/2500),(84307/200000)), ((288453/500000),(874841/1000000)), ((424457/1000000),(432487/500000)), ((105979/200000),(874841/1000000)), ((51701/100000),(876211/1000000)), ((347033/1000000),(10157/15625)), ((160521/500000),(308779/500000)), ((143691/500000),(129021/200000)), ((568053/1000000),(876209/1000000)), ((186153/250000),1), ((123791/1000000),(31657/55000)), ((309/2500),(231959/500000)), ((854947/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(51701/100000)⟩, ⟨1,1,false,(84307/200000)⟩, ⟨1,2,true,(288453/500000)⟩, ⟨2,10,true,(186153/250000)⟩, ⟨3,3,false,(432487/500000)⟩, ⟨4,12,false,(231959/500000)⟩, ⟨5,8,true,(143691/500000)⟩, ⟨6,8,false,(129021/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123789/1000000),(18081/62500)), ((309/2500),(84307/200000)), ((288453/500000),(34981/40000)), ((424457/1000000),(432487/500000)), ((105979/200000),(34981/40000)), ((51701/100000),(876153/1000000)), ((347073/1000000),(324941/500000)), ((32113/100000),(616259/1000000)), ((143691/500000),(129021/200000)), ((568053/1000000),(876209/1000000)), ((186153/250000),1), ((123791/1000000),(31657/55000)), ((12361/100000),(231959/500000)), ((854947/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(32113/100000)⟩, ⟨8,6,true,(347073/1000000)⟩, ⟨9,6,false,(324941/500000)⟩, ⟨10,7,false,(616259/1000000)⟩, ⟨11,2,false,(34981/40000)⟩, ⟨12,4,false,(34981/40000)⟩, ⟨13,5,false,(876153/1000000)⟩, ⟨14,12,true,(12361/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(84307/200000)), ((288453/500000),(34981/40000)), ((106117/250000),(432487/500000)), ((105981/200000),(34981/40000)), ((517211/1000000),(876153/1000000)), ((347073/1000000),(324941/500000)), ((32113/100000),(616259/1000000)), ((143691/500000),(129021/200000)), ((568141/1000000),(876209/1000000)), ((186153/250000),1), ((123791/1000000),(31657/55000)), ((12361/100000),(231959/500000)), ((855007/1000000),1)]
def cutGroup2 : List Cut := [⟨15,1,true,(12361/100000)⟩, ⟨16,9,true,(568141/1000000)⟩, ⟨17,3,true,(106117/250000)⟩, ⟨18,4,true,(105981/200000)⟩, ⟨19,0,true,(15481/125000)⟩, ⟨20,1,true,(6181/50000)⟩, ⟨0,5,true,(517211/1000000)⟩, ⟨21,13,true,(855007/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(421219/1000000)), ((288463/500000),(174903/200000)), ((106117/250000),(432407/500000)), ((105981/200000),(34981/40000)), ((517211/1000000),(876153/1000000)), ((347073/1000000),(324941/500000)), ((32113/100000),(616259/1000000)), ((143691/500000),(129021/200000)), ((568141/1000000),(876209/1000000)), ((37251/50000),1), ((2477/20000),(31657/55000)), ((6181/50000),(115887/250000)), ((855007/1000000),1)]
def cutGroup3 : List Cut := [⟨22,12,true,(6181/50000)⟩, ⟨23,11,true,(2477/20000)⟩, ⟨1,1,false,(421219/1000000)⟩, ⟨1,2,true,(288463/500000)⟩, ⟨2,2,false,(174903/200000)⟩, ⟨2,10,true,(37251/50000)⟩, ⟨3,3,false,(432407/500000)⟩, ⟨4,12,false,(115887/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(421219/1000000)), ((288463/500000),(174903/200000)), ((106117/250000),(432407/500000)), ((105981/200000),(174903/200000)), ((517211/1000000),(876153/1000000)), ((43389/125000),(649519/1000000)), ((64237/200000),(616207/1000000)), ((143701/500000),(16119/25000)), ((568141/1000000),(17523/20000)), ((37251/50000),1), ((2477/20000),(31657/55000)), ((6181/50000),(115887/250000)), ((855007/1000000),1)]
def cutGroup4 : List Cut := [⟨24,9,false,(17523/20000)⟩, ⟨5,8,true,(143701/500000)⟩, ⟨6,8,false,(16119/25000)⟩, ⟨7,7,true,(64237/200000)⟩, ⟨8,6,true,(43389/125000)⟩, ⟨9,6,false,(649519/1000000)⟩, ⟨10,7,false,(616207/1000000)⟩, ⟨25,4,false,(174903/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(210591/500000)), ((288463/500000),(109311/125000)), ((106117/250000),(432401/500000)), ((264971/500000),(109311/125000)), ((517227/1000000),(876153/1000000)), ((43389/125000),(649519/1000000)), ((64237/200000),(616207/1000000)), ((143701/500000),(16119/25000)), ((142049/250000),(17523/20000)), ((745051/1000000),1), ((2477/20000),(31657/55000)), ((6181/50000),(115887/250000)), ((855007/1000000),1)]
def cutGroup5 : List Cut := [⟨11,2,false,(109311/125000)⟩, ⟨12,4,false,(109311/125000)⟩, ⟨16,9,true,(142049/250000)⟩, ⟨18,4,true,(264971/500000)⟩, ⟨0,5,true,(517227/1000000)⟩, ⟨1,1,false,(210591/500000)⟩, ⟨2,10,true,(745051/1000000)⟩, ⟨3,3,false,(432401/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨4,12,false,(231739/500000)⟩, ⟨6,8,false,(80591/125000)⟩, ⟨7,7,true,(80299/250000)⟩, ⟨8,6,true,(347129/1000000)⟩, ⟨9,6,false,(324737/500000)⟩, ⟨16,9,true,(568207/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  exact coordinate_bounds p hbox hs hstate43


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmppmmm
