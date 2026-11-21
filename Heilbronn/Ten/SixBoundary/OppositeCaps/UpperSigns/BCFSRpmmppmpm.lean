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

/-! The scalar contradiction of the BC/FS route Rpmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmpm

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

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht18
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb18 = some (Bracket.fact (3,7,9) true))
  let tb19 := (Bracket.fact (3,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨159, false, (23729139/62750000)⟩, ⟨379, false, (1591026237158693/3150050000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (34511302622267/50200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20437254596029/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (2609133951091/15687500000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (23729139/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((23729139/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (1591026237158693/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((1591026237158693/3150050000000000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20437254596029/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20437254596029/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252816474597/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252816474597/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (2609133951091/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-2609133951091/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,6,9⟩
def clause : Clause := [[(-1,[34, 469]), (-1,[46, 349]), (1,[49, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,7,9⟩
def clause : Clause := [[(-1,[34, 479]), (-1,[47, 349]), (1,[49, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,3,4⟩
def clause : Clause := [[(-1,[29, 349]), (1,[39, 249]), (-1,[49, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [[(-1,[39, 479]), (-1,[49, 379]), (1,[79, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(-1,[239, 479]), (-1,[249, 379]), (1,[279, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(1,[349, 579]), (-1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 2 3 5 7 9
def clause : Clause := [[(-1,[357, 29]), (-1,[579, 23]), (-1,[379, 25]), (1,[359, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(1,[347, 259]), (-1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(-1,[367, 259]), (1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 3 4 7 9
def clause : Clause := [[(1,[347, 269]), (-1,[479, 236]), (-1,[379, 246]), (-1,[349, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 0 4 7 9
def clause : Clause := [[(-1,[47, 369]), (-1,[479, 36]), (1,[79, 346]), (-1,[49, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 3 4 5 9
def clause : Clause := [[(-1,[345, 679]), (-1,[459, 367]), (1,[359, 467]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,2,0,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(-1,[27, 567]), (-1,[57, 267]), (1,[67, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (1,[679, 35]), (-1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [[(-1,[46, 279]), (-1,[469, 27]), (1,[69, 247]), (-1,[49, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 2 4 7 9
def clause : Clause := [[(-1,[247, 369]), (-1,[479, 236]), (1,[279, 346]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (1,[239, 67]), (-1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(-1,[234, 479]), (-1,[247, 349]), (1,[249, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(-1,[26, 567]), (1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(1,[346, 679]), (-1,[367, 469]), (-1,[369, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,3,4,6⟩
def clause : Clause := [[(1,[37, 467]), (-1,[47, 367]), (-1,[67, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(1,[237, 467]), (-1,[247, 367]), (-1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (-1,[257, 379]), (1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(-1,[347, 567]), (1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(1,[347, 579]), (-1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 4 2 5 6 7
def clause : Clause := [[(-1,[256, 47]), (-1,[567, 24]), (1,[267, 45]), (-1,[257, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (1,[269, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 5 3 4 6 7
def clause : Clause := [[(-1,[346, 57]), (1,[467, 35]), (-1,[367, 45]), (-1,[347, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 5 0 4 6 7
def clause : Clause := [[(-1,[46, 257]), (-1,[467, 25]), (1,[67, 245]), (-1,[47, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 49, 20], ⟨69, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [11, 49, 20], ⟨79, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [8, 42, 22], ⟨269, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [7, 29, 22], ⟨347, false, (454331/1000000)⟩⟩, ⟨.polynomial 4, [6, 30, 18], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 5, [63, 51, 60, 57, 18], ⟨13, true, (54697/500000)⟩⟩, ⟨.polynomial 6, [63, 50, 61, 53, 17], ⟨29, true, (52779/500000)⟩⟩, ⟨.polynomial 7, [65, 39, 1, 50, 19], ⟨123, true, (54229/500000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (54229/500000)⟩, ⟨29, true, (52779/500000)⟩, ⟨13, true, (54697/500000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨347, false, (454331/1000000)⟩, ⟨269, false, (100899/200000)⟩, ⟨79, false, (46733/100000)⟩, ⟨69, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 38, 59, 51, 20], ⟨239, true, (63289/500000)⟩⟩, ⟨.polynomial 9, [40, 36, 39, 37, 10], ⟨356, true, (144909/1000000)⟩⟩, ⟨.polynomial 10, [67, 30, 59, 49, 20], ⟨246, true, (26061/200000)⟩⟩, ⟨.polynomial 11, [64, 31, 60, 44, 21], ⟨346, true, (42733/250000)⟩⟩, ⟨.polynomial 12, [22, 8, 65, 31, 45], ⟨47, false, (511563/1000000)⟩⟩, ⟨.polynomial 13, [65, 31, 58, 45, 8], ⟨15, true, (298699/1000000)⟩⟩, ⟨.polynomial 13, [66, 32, 59, 46, 23], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 14, [58, 32, 53, 45, 18], ⟨259, true, (71871/250000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (71871/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨15, true, (298699/1000000)⟩, ⟨47, false, (511563/1000000)⟩, ⟨346, true, (42733/250000)⟩, ⟨246, true, (26061/200000)⟩, ⟨356, true, (144909/1000000)⟩, ⟨239, true, (63289/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [5, 31, 53, 36, 13], ⟨456, true, (123493/1000000)⟩⟩, ⟨.polynomial 16, [46, 36, 43, 39, 13], ⟨179, true, (5711/50000)⟩⟩, ⟨.polynomial 17, [11, 51, 65, 9, 24], ⟨39, true, (183803/1000000)⟩⟩, ⟨.polynomial 18, [12, 40, 63, 58, 29], ⟨129, true, (22397/200000)⟩⟩, ⟨.polynomial 19, [1, 41, 64, 53, 30], ⟨139, true, (68997/500000)⟩⟩, ⟨.polynomial 20, [2, 40, 68, 47, 25], ⟨79, true, (127503/500000)⟩⟩, ⟨.polynomial 21, [13, 41, 61, 48, 26], ⟨279, true, (124283/500000)⟩⟩, ⟨.polynomial 22, [53, 42, 49, 47, 27], ⟨579, true, (109507/1000000)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (109507/1000000)⟩, ⟨279, true, (124283/500000)⟩, ⟨79, true, (127503/500000)⟩, ⟨139, true, (68997/500000)⟩, ⟨129, true, (22397/200000)⟩, ⟨39, true, (183803/1000000)⟩, ⟨179, true, (5711/50000)⟩, ⟨456, true, (123493/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [9, 17, 0, 82, 50, 80, 26], ⟨27, true, (20409/200000)⟩⟩, ⟨.polynomial 24, [53, 82, 60, 78, 67, 74, 12], ⟨236, true, (65679/500000)⟩⟩, ⟨.polynomial 25, [45, 78, 52, 76, 59, 71, 34], ⟨347, true, (290371/1000000)⟩⟩, ⟨.polynomial 25, [46, 79, 53, 77, 60, 72, 23], ⟨59, true, (105453/250000)⟩⟩, ⟨.polynomial 26, [77, 12, 48, 84, 75, 65, 27], ⟨245, true, (299/1000)⟩⟩, ⟨.polynomial 27, [17, 65, 57, 0, 2, 66, 36], ⟨467, true, (93903/1000000)⟩⟩, ⟨.polynomial 28, [49, 73, 56, 1, 63, 66, 26], ⟨259, true, (191391/500000)⟩⟩, ⟨.polynomial 29, [59, 0, 57, 68, 58, 67, 38], ⟨679, true, (93221/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (93221/1000000)⟩, ⟨259, true, (191391/500000)⟩, ⟨467, true, (93903/1000000)⟩, ⟨245, true, (299/1000)⟩, ⟨59, true, (105453/250000)⟩, ⟨347, true, (290371/1000000)⟩, ⟨236, true, (65679/500000)⟩, ⟨27, true, (20409/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [84, 12, 62, 87, 4, 24, 37], ⟨39, true, (163/800)⟩⟩, ⟨.polynomial 31, [52, 7, 59, 22, 66, 68, 29], ⟨269, true, (124483/500000)⟩⟩, ⟨.polynomial 32, [91, 61, 81, 8, 27, 22, 40], ⟨36, true, (141641/1000000)⟩⟩, ⟨.polynomial 33, [83, 62, 54, 0, 82, 63, 33], ⟨346, true, (27727/125000)⟩⟩, ⟨.polynomial 34, [77, 63, 57, 10, 16, 0, 42], ⟨136, true, (4757/40000)⟩⟩, ⟨.polynomial 35, [23, 63, 55, 4, 82, 16, 39], ⟨17, true, (152883/1000000)⟩⟩, ⟨.polynomial 36, [95, 53, 85, 75, 31, 21, 44], ⟨56, true, (34913/250000)⟩⟩, ⟨.polynomial 37, [96, 7, 86, 74, 32, 9, 45], ⟨67, true, (102033/1000000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (102033/1000000)⟩, ⟨56, true, (34913/250000)⟩, ⟨17, true, (152883/1000000)⟩, ⟨136, true, (4757/40000)⟩, ⟨346, true, (27727/125000)⟩, ⟨36, true, (141641/1000000)⟩, ⟨269, true, (124483/500000)⟩, ⟨39, true, (163/800)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (102033/1000000)⟩, ⟨56, true, (34913/250000)⟩, ⟨17, true, (152883/1000000)⟩, ⟨136, true, (4757/40000)⟩, ⟨346, true, (27727/125000)⟩, ⟨36, true, (141641/1000000)⟩, ⟨269, true, (124483/500000)⟩, ⟨679, true, (93221/1000000)⟩, ⟨347, true, (290371/1000000)⟩, ⟨236, true, (65679/500000)⟩, ⟨27, true, (20409/200000)⟩, ⟨579, true, (109507/1000000)⟩, ⟨279, true, (124283/500000)⟩, ⟨79, true, (127503/500000)⟩, ⟨139, true, (68997/500000)⟩, ⟨179, true, (5711/50000)⟩, ⟨456, true, (123493/1000000)⟩, ⟨246, true, (26061/200000)⟩, ⟨356, true, (144909/1000000)⟩, ⟨29, true, (52779/500000)⟩, ⟨159, false, (23729139/62750000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 13, 14, 15, 16, 17, 18, 19, 22, 23, 29, 30, 33, 40, 42, 43, 44, 46, 47, 48, 50, 52, 56, 58, 59, 62, 63, 64, 65, 67, 68, 70, 72, 73, 74, 75, 77, 79, 81, 84, 85, 87, 89, 92, 93, 94, 95, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [41, 7, 34, 37, 40, 29, 21], ⟨467, true, (11249/100000)⟩⟩, ⟨.polynomial 39, [6, 1, 38], ⟨37, true, (168337/500000)⟩⟩, ⟨.polynomial 40, [51, 3, 18], ⟨45, true, (71229/200000)⟩⟩, ⟨.polynomial 41, [30, 16, 34], ⟨47, false, (122831/250000)⟩⟩, ⟨.polynomial 42, [51, 6, 34], ⟨15, true, (338883/1000000)⟩⟩, ⟨.polynomial 43, [52, 18, 16], ⟨59, true, (457513/1000000)⟩⟩, ⟨.polynomial 44, [15, 48, 43], ⟨237, true, (158679/500000)⟩⟩, ⟨.polynomial 45, [24, 49, 6], ⟨247, true, (67159/200000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (67159/200000)⟩, ⟨237, true, (158679/500000)⟩, ⟨59, true, (457513/1000000)⟩, ⟨15, true, (338883/1000000)⟩, ⟨47, false, (122831/250000)⟩, ⟨45, true, (71229/200000)⟩, ⟨37, true, (168337/500000)⟩, ⟨467, true, (11249/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [32, 20, 39], ⟨247, false, (534929/1000000)⟩⟩, ⟨.polynomial 47, [17, 32, 40], ⟨379, false, (5537/12500)⟩⟩, ⟨.polynomial 48, [32, 48, 30], ⟨139, false, (70081/125000)⟩⟩, ⟨.polynomial 49, [29, 32, 47], ⟨569, false, (12877/25000)⟩⟩, ⟨.polynomial 50, [49, 48, 19], ⟨379, true, (279221/1000000)⟩⟩, ⟨.polynomial 51, [45, 44, 28], ⟨149, true, (15011/50000)⟩⟩, ⟨.polynomial 52, [13, 45, 21], ⟨469, true, (298711/1000000)⟩⟩, ⟨.polynomial 53, [44, 26, 22], ⟨569, true, (18483/62500)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (18483/62500)⟩, ⟨469, true, (298711/1000000)⟩, ⟨149, true, (15011/50000)⟩, ⟨379, true, (279221/1000000)⟩, ⟨569, false, (12877/25000)⟩, ⟨139, false, (70081/125000)⟩, ⟨379, false, (5537/12500)⟩, ⟨247, false, (534929/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [9, 6], ⟨239, true, (179941/1000000)⟩⟩, ⟨.polynomial 55, [11, 5], ⟨69, true, (45431/200000)⟩⟩, ⟨.polynomial 56, [11, 9], ⟨234, true, (15141/100000)⟩⟩, ⟨.polynomial 57, [14], ⟨13, true, (338883/1000000)⟩⟩, ⟨.polynomial 58, [55], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 59, [60], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [18, 21, 22, 71, 78, 3, 15], ⟨236, true, (147597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [50, 8, 5, 72, 50], ⟨69, false, (447619/1000000)⟩⟩]
def state7 : List Endpoint := [⟨69, false, (447619/1000000)⟩, ⟨236, true, (147597/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (338883/1000000)⟩, ⟨234, true, (15141/100000)⟩, ⟨69, true, (45431/200000)⟩, ⟨239, true, (179941/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [51, 9, 6, 73, 79, 68], ⟨246, true, (67039/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, false⟩, [52, 10, 7, 74, 22, 59], ⟨456, true, (137053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 37, 39, 73, 78, 69, 32], ⟨267, true, (114977/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [53, 38, 40, 74, 77, 65], ⟨357, true, (46419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 46, 71, 5, 38, 26, 75], ⟨67, true, (31209/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [53, 60, 41, 21, 12, 52], ⟨379, false, (50373/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [9, 63, 33, 34, 81, 10], ⟨36, true, (75459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,4, true⟩, [54, 62, 18, 39, 82, 58], ⟨47, false, (85883/200000)⟩⟩]
def state8 : List Endpoint := [⟨47, false, (85883/200000)⟩, ⟨36, true, (75459/500000)⟩, ⟨379, false, (50373/125000)⟩, ⟨67, true, (31209/250000)⟩, ⟨357, true, (46419/250000)⟩, ⟨267, true, (114977/1000000)⟩, ⟨456, true, (137053/1000000)⟩, ⟨246, true, (67039/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,6, true⟩, [55, 63, 19, 40, 1, 81, 8], ⟨67, false, (197579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [56, 64, 20, 41, 14, 57], ⟨247, false, (464637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [57, 65, 21, 42, 17, 78], ⟨279, true, (254757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [58, 66, 22, 43, 58], ⟨347, false, (45411/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,9, false⟩, [59, 67, 23, 44, 74, 70], ⟨579, true, (109531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [60, 68, 24, 45, 51, 23], ⟨179, true, (7311/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [59, 22, 74, 56, 94, 92, 57], ⟨26, true, (5269/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [60, 2, 26, 11, 95, 93, 58], ⟨27, true, (12601/100000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (12601/100000)⟩, ⟨26, true, (5269/50000)⟩, ⟨179, true, (7311/62500)⟩, ⟨579, true, (109531/1000000)⟩, ⟨347, false, (45411/100000)⟩, ⟨279, true, (254757/1000000)⟩, ⟨247, false, (464637/1000000)⟩, ⟨67, false, (197579/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, true, (12601/100000)⟩, ⟨26, true, (5269/50000)⟩, ⟨179, true, (7311/62500)⟩, ⟨579, true, (109531/1000000)⟩, ⟨347, false, (45411/100000)⟩, ⟨279, true, (254757/1000000)⟩, ⟨247, false, (464637/1000000)⟩, ⟨67, false, (197579/1000000)⟩, ⟨47, false, (85883/200000)⟩, ⟨36, true, (75459/500000)⟩, ⟨379, false, (50373/125000)⟩, ⟨67, true, (31209/250000)⟩, ⟨357, true, (46419/250000)⟩, ⟨267, true, (114977/1000000)⟩, ⟨456, true, (137053/1000000)⟩, ⟨246, true, (67039/500000)⟩, ⟨236, true, (147597/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (338883/1000000)⟩, ⟨469, true, (298711/1000000)⟩, ⟨379, true, (279221/1000000)⟩, ⟨139, false, (70081/125000)⟩, ⟨15, true, (338883/1000000)⟩, ⟨467, true, (11249/100000)⟩, ⟨56, true, (34913/250000)⟩, ⟨679, true, (93221/1000000)⟩, ⟨347, true, (290371/1000000)⟩, ⟨139, true, (68997/500000)⟩, ⟨29, true, (52779/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨349, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 25, 27, 29, 35, 39, 41, 47, 48, 54, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 3, 21, 12, 19, 23, 49], ⟨17, true, (27493/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [11, 27, 44, 45, 28, 47], ⟨346, true, (227171/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [12, 28, 45, 46, 14, 47], ⟨356, true, (20301/100000)⟩⟩, ⟨.polynomial 60, [12, 14, 47], ⟨37, true, (184377/500000)⟩⟩, ⟨.polynomial 61, [56, 29, 18], ⟨45, true, (73941/200000)⟩⟩, ⟨.polynomial 62, [57, 16, 29], ⟨47, true, (165163/500000)⟩⟩, ⟨.polynomial 62, [14, 17, 30], ⟨46, false, (192089/1000000)⟩⟩, ⟨.polynomial 1, [42, 1, 46], ⟨79, false, (104001/250000)⟩⟩]
def state10 : List Endpoint := [⟨79, false, (104001/250000)⟩, ⟨46, false, (192089/1000000)⟩, ⟨47, true, (165163/500000)⟩, ⟨45, true, (73941/200000)⟩, ⟨37, true, (184377/500000)⟩, ⟨356, true, (20301/100000)⟩, ⟨346, true, (227171/1000000)⟩, ⟨17, true, (27493/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [58, 7, 46], ⟨15, true, (50743/125000)⟩⟩, ⟨.polynomial 64, [25, 56, 6], ⟨235, true, (443607/1000000)⟩⟩, ⟨.polynomial 65, [26, 23, 54], ⟨237, true, (177787/500000)⟩⟩, ⟨.polynomial 66, [26, 58, 25], ⟨245, true, (364131/1000000)⟩⟩, ⟨.polynomial 67, [27, 25, 36], ⟨247, true, (72309/200000)⟩⟩, ⟨.polynomial 67, [19, 26, 37], ⟨246, false, (23717/100000)⟩⟩, ⟨.polynomial 68, [1, 19, 53], ⟨249, true, (354651/500000)⟩⟩, ⟨.polynomial 68, [47, 2, 54], ⟨279, false, (8439/20000)⟩⟩]
def state11 : List Endpoint := [⟨279, false, (8439/20000)⟩, ⟨249, true, (354651/500000)⟩, ⟨246, false, (23717/100000)⟩, ⟨247, true, (72309/200000)⟩, ⟨245, true, (364131/1000000)⟩, ⟨237, true, (177787/500000)⟩, ⟨235, true, (443607/1000000)⟩, ⟨15, true, (50743/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [56, 55, 18], ⟨149, true, (4734/15625)⟩⟩, ⟨.polynomial 70, [71, 45, 36, 63, 35], ⟨39, true, (76067/200000)⟩⟩, ⟨.polynomial 10, [75, 38, 70, 3, 53], ⟨246, true, (135773/1000000)⟩⟩, ⟨.polynomial 71, [54, 37, 73, 2, 65], ⟨14, false, (187121/250000)⟩⟩, ⟨.polynomial 72, [20, 57, 70, 33, 27], ⟨257, true, (14179/125000)⟩⟩, ⟨.polynomial 73, [17, 60, 15, 42, 25], ⟨79, true, (69657/250000)⟩⟩, ⟨.polynomial 74, [11, 61, 9, 43, 26], ⟨279, true, (2361/8000)⟩⟩, ⟨.polynomial 18, [52, 6, 72, 8, 58], ⟨129, true, (14587/125000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (14587/125000)⟩, ⟨279, true, (2361/8000)⟩, ⟨79, true, (69657/250000)⟩, ⟨257, true, (14179/125000)⟩, ⟨14, false, (187121/250000)⟩, ⟨246, true, (135773/1000000)⟩, ⟨39, true, (76067/200000)⟩, ⟨149, true, (4734/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [6, 7, 73, 70, 59], ⟨139, true, (53547/250000)⟩⟩, ⟨.polynomial 24, [69, 82, 38, 79, 14, 77, 33], ⟨236, true, (187549/1000000)⟩⟩, ⟨.polynomial 25, [65, 79, 47, 21, 72, 76, 60], ⟨347, true, (328839/1000000)⟩⟩, ⟨.polynomial 25, [66, 80, 48, 22, 73, 77, 31], ⟨59, true, (19117/40000)⟩⟩, ⟨.polynomial 75, [72, 0, 49, 53, 71, 78, 64], ⟨679, true, (52533/500000)⟩⟩, ⟨.polynomial 76, [0, 24, 68, 54, 49, 79, 63], ⟨467, true, (7539/62500)⟩⟩, ⟨.polynomial 28, [69, 20, 51, 18, 76, 9, 34], ⟨259, true, (244049/500000)⟩⟩, ⟨.polynomial 29, [75, 0, 52, 78, 74, 10, 64], ⟨679, true, (108779/1000000)⟩⟩]
def state13 : List Endpoint := [⟨679, true, (108779/1000000)⟩, ⟨259, true, (244049/500000)⟩, ⟨467, true, (7539/62500)⟩, ⟨679, true, (52533/500000)⟩, ⟨59, true, (19117/40000)⟩, ⟨347, true, (328839/1000000)⟩, ⟨236, true, (187549/1000000)⟩, ⟨139, true, (53547/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [71, 6, 53, 13, 78, 45, 36], ⟨269, true, (297607/1000000)⟩⟩, ⟨.polynomial 77, [87, 46, 31, 33, 85, 22, 39], ⟨36, true, (101391/500000)⟩⟩, ⟨.polynomial 78, [86, 11, 54, 34, 85, 47, 40], ⟨69, true, (62363/200000)⟩⟩, ⟨.polynomial 33, [29, 78, 74, 1, 86, 79, 27], ⟨346, true, (137163/500000)⟩⟩, ⟨.polynomial 34, [84, 79, 19, 10, 12, 0, 68], ⟨136, true, (75063/500000)⟩⟩, ⟨.polynomial 79, [24, 80, 76, 11, 22, 81, 21], ⟨346, true, (277357/1000000)⟩⟩, ⟨.polynomial 35, [29, 59, 76, 20, 88, 13, 68], ⟨17, true, (223959/1000000)⟩⟩, ⟨.polynomial 80, [97, 7, 21, 52, 68, 83, 46], ⟨239, true, (40277/125000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (40277/125000)⟩, ⟨17, true, (223959/1000000)⟩, ⟨346, true, (277357/1000000)⟩, ⟨136, true, (75063/500000)⟩, ⟨346, true, (137163/500000)⟩, ⟨69, true, (62363/200000)⟩, ⟨36, true, (101391/500000)⟩, ⟨269, true, (297607/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨239, true, (40277/125000)⟩, ⟨17, true, (223959/1000000)⟩, ⟨346, true, (277357/1000000)⟩, ⟨136, true, (75063/500000)⟩, ⟨69, true, (62363/200000)⟩, ⟨36, true, (101391/500000)⟩, ⟨269, true, (297607/1000000)⟩, ⟨679, true, (108779/1000000)⟩, ⟨467, true, (7539/62500)⟩, ⟨347, true, (328839/1000000)⟩, ⟨236, true, (187549/1000000)⟩, ⟨279, true, (2361/8000)⟩, ⟨79, true, (69657/250000)⟩, ⟨14, false, (187121/250000)⟩, ⟨246, true, (135773/1000000)⟩, ⟨39, true, (76067/200000)⟩, ⟨246, false, (23717/100000)⟩, ⟨46, false, (192089/1000000)⟩, ⟨356, true, (20301/100000)⟩, ⟨27, true, (12601/100000)⟩, ⟨26, true, (5269/50000)⟩, ⟨579, true, (109531/1000000)⟩, ⟨247, false, (464637/1000000)⟩, ⟨47, false, (85883/200000)⟩, ⟨267, true, (114977/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨139, false, (70081/125000)⟩, ⟨29, true, (52779/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 14, 17, 18, 20, 21, 22, 26, 33, 37, 40, 41, 43, 46, 48, 53, 57, 58, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 95, 96, 97, 98] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [52, 7, 48, 24, 28, 8, 31], ⟨67, true, (25101/200000)⟩⟩, ⟨.polynomial 81, [6, 18, 3], ⟨34, true, (5761/20000)⟩⟩, ⟨.polynomial 39, [7, 1, 45], ⟨37, true, (421287/1000000)⟩⟩, ⟨.polynomial 82, [52, 2, 11], ⟨47, true, (339129/1000000)⟩⟩, ⟨.polynomial 41, [0, 16, 42], ⟨49, true, (710757/1000000)⟩⟩, ⟨.polynomial 42, [52, 6, 42], ⟨15, true, (409959/1000000)⟩⟩, ⟨.polynomial 83, [16, 22, 8], ⟨234, true, (28467/125000)⟩⟩, ⟨.polynomial 84, [17, 52, 25], ⟨235, true, (483559/1000000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (483559/1000000)⟩, ⟨234, true, (28467/125000)⟩, ⟨15, true, (409959/1000000)⟩, ⟨49, true, (710757/1000000)⟩, ⟨47, true, (339129/1000000)⟩, ⟨37, true, (421287/1000000)⟩, ⟨34, true, (5761/20000)⟩, ⟨67, true, (25101/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [18, 32, 51], ⟨237, true, (197763/500000)⟩⟩, ⟨.polynomial 45, [23, 33, 17], ⟨247, true, (185687/500000)⟩⟩, ⟨.polynomial 46, [0, 41, 48], ⟨279, false, (412121/1000000)⟩⟩, ⟨.polynomial 46, [1, 22, 49], ⟨249, true, (759499/1000000)⟩⟩, ⟨.polynomial 50, [55, 54, 19], ⟨379, true, (294779/1000000)⟩⟩, ⟨.polynomial 52, [21, 51, 20], ⟨469, true, (322403/1000000)⟩⟩, ⟨.polynomial 57, [8], ⟨13, true, (409959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [38, 23, 14, 64, 68, 8, 6], ⟨236, true, (98949/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (98949/500000)⟩, ⟨13, true, (409959/1000000)⟩, ⟨469, true, (322403/1000000)⟩, ⟨379, true, (294779/1000000)⟩, ⟨249, true, (759499/1000000)⟩, ⟨279, false, (412121/1000000)⟩, ⟨247, true, (185687/500000)⟩, ⟨237, true, (197763/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [50, 2, 20, 65, 50], ⟨69, false, (423927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [51, 3, 21, 66, 69, 5], ⟨246, true, (145871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [52, 4, 22, 67, 46, 49], ⟨269, false, (402151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [53, 57, 31, 15, 4, 45, 46], ⟨137, false, (530897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 41, 32, 67, 40, 65, 26], ⟨267, true, (61943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 39, 66, 5, 40, 18, 68], ⟨67, true, (28489/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [44, 30, 1, 4, 11, 60], ⟨679, false, (148057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,5, false⟩, [54, 61, 34, 13, 15, 48, 67], ⟨357, true, (201479/1000000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (201479/1000000)⟩, ⟨679, false, (148057/1000000)⟩, ⟨67, true, (28489/200000)⟩, ⟨267, true, (61943/500000)⟩, ⟨137, false, (530897/1000000)⟩, ⟨269, false, (402151/1000000)⟩, ⟨246, true, (145871/1000000)⟩, ⟨69, false, (423927/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [50, 64, 27, 26, 77, 76, 74], ⟨26, true, (10709/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [51, 65, 28, 27, 23, 10], ⟨36, true, (108841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,6, true⟩, [56, 64, 13, 35, 0, 75, 9], ⟨67, false, (10457/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,9, true⟩, [57, 65, 14, 36, 42, 22], ⟨79, true, (59271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [58, 66, 15, 37, 21, 59], ⟨247, false, (54943/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 67, 16, 38, 13, 11, 10], ⟨267, false, (139121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [60, 68, 17, 39, 30, 18], ⟨279, true, (153601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [61, 69, 18, 40, 61], ⟨347, false, (54819/125000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (54819/125000)⟩, ⟨279, true, (153601/500000)⟩, ⟨267, false, (139121/1000000)⟩, ⟨247, false, (54943/125000)⟩, ⟨79, true, (59271/200000)⟩, ⟨67, false, (10457/62500)⟩, ⟨36, true, (108841/500000)⟩, ⟨26, true, (10709/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, false, (54819/125000)⟩, ⟨279, true, (153601/500000)⟩, ⟨267, false, (139121/1000000)⟩, ⟨247, false, (54943/125000)⟩, ⟨79, true, (59271/200000)⟩, ⟨67, false, (10457/62500)⟩, ⟨26, true, (10709/100000)⟩, ⟨357, true, (201479/1000000)⟩, ⟨679, false, (148057/1000000)⟩, ⟨67, true, (28489/200000)⟩, ⟨267, true, (61943/500000)⟩, ⟨137, false, (530897/1000000)⟩, ⟨269, false, (402151/1000000)⟩, ⟨246, true, (145871/1000000)⟩, ⟨69, false, (423927/1000000)⟩, ⟨469, true, (322403/1000000)⟩, ⟨379, true, (294779/1000000)⟩, ⟨234, true, (28467/125000)⟩, ⟨346, true, (277357/1000000)⟩, ⟨679, true, (108779/1000000)⟩, ⟨467, true, (7539/62500)⟩, ⟨347, true, (328839/1000000)⟩, ⟨14, false, (187121/250000)⟩, ⟨29, true, (52779/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 25, 34, 39, 40, 41, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 5,9, false⟩, [25, 33, 16, 21, 38, 35], ⟨579, true, (55641/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [25, 0, 17, 8, 47, 45, 24], ⟨27, true, (6397/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [26, 1, 18, 9, 26], ⟨357, false, (21683/62500)⟩⟩, ⟨.polynomial 62, [45, 12, 23], ⟨47, true, (356069/1000000)⟩⟩, ⟨.polynomial 1, [0, 8, 37], ⟨49, true, (46589/62500)⟩⟩, ⟨.polynomial 1, [34, 1, 38], ⟨79, false, (390261/1000000)⟩⟩, ⟨.polynomial 67, [19, 16, 26], ⟨247, true, (390381/1000000)⟩⟩, ⟨.polynomial 67, [10, 20, 17], ⟨467, false, (169787/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, false, (169787/1000000)⟩, ⟨247, true, (390381/1000000)⟩, ⟨79, false, (390261/1000000)⟩, ⟨49, true, (46589/62500)⟩, ⟨47, true, (356069/1000000)⟩, ⟨357, false, (21683/62500)⟩, ⟨27, true, (6397/50000)⟩, ⟨579, true, (55641/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 68, [1, 9, 41], ⟨249, true, (790583/1000000)⟩⟩, ⟨.polynomial 68, [35, 2, 42], ⟨279, false, (196557/500000)⟩⟩, ⟨.polynomial 3, [31, 26, 43], ⟨349, true, (358309/500000)⟩⟩, ⟨.polynomial 6, [56, 51, 54, 6, 33], ⟨29, true, (112583/1000000)⟩⟩, ⟨.polynomial 85, [25, 13, 3, 22, 15], ⟨269, true, (324777/1000000)⟩⟩, ⟨.polynomial 86, [30, 46, 6, 2, 39], ⟨347, true, (343337/1000000)⟩⟩, ⟨.polynomial 87, [20, 29, 56, 1, 28], ⟨246, true, (38173/250000)⟩⟩, ⟨.polynomial 88, [21, 46, 24, 54, 17], ⟨56, true, (166809/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (166809/1000000)⟩, ⟨246, true, (38173/250000)⟩, ⟨347, true, (343337/1000000)⟩, ⟨269, true, (324777/1000000)⟩, ⟨29, true, (112583/1000000)⟩, ⟨349, true, (358309/500000)⟩, ⟨279, false, (196557/500000)⟩, ⟨249, true, (790583/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 89, [1, 53, 26, 34, 8], ⟨236, true, (286011/1000000)⟩⟩, ⟨.polynomial 90, [2, 36, 27, 32, 29], ⟨467, true, (140621/1000000)⟩⟩, ⟨.polynomial 91, [55, 33, 54, 0, 26], ⟨346, true, (145421/500000)⟩⟩, ⟨.polynomial 72, [17, 50, 60, 29, 24], ⟨257, true, (17497/125000)⟩⟩, ⟨.polynomial 92, [16, 57, 29, 6, 12], ⟨37, true, (241541/500000)⟩⟩, ⟨.polynomial 73, [0, 54, 17, 37, 15], ⟨347, true, (384071/1000000)⟩⟩, ⟨.polynomial 93, [15, 59, 32, 0, 14], ⟨237, true, (123517/250000)⟩⟩, ⟨.polynomial 74, [0, 56, 16, 39, 23], ⟨279, true, (91793/250000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (91793/250000)⟩, ⟨237, true, (123517/250000)⟩, ⟨347, true, (384071/1000000)⟩, ⟨37, true, (241541/500000)⟩, ⟨257, true, (17497/125000)⟩, ⟨346, true, (145421/500000)⟩, ⟨467, true, (140621/1000000)⟩, ⟨236, true, (286011/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 74, [1, 57, 17, 40, 14], ⟨347, true, (102403/250000)⟩⟩, ⟨.polynomial 94, [2, 24, 5, 41, 15], ⟨357, true, (244821/1000000)⟩⟩, ⟨.polynomial 95, [1, 58, 0, 60, 37], ⟨457, true, (1433/12500)⟩⟩, ⟨.polynomial 96, [2, 58, 64, 0, 19], ⟨357, true, (71789/250000)⟩⟩, ⟨.polynomial 97, [0, 61, 44, 1, 28], ⟨579, true, (137951/1000000)⟩⟩, ⟨.polynomial 98, [66, 0, 45, 60, 26], ⟨679, true, (29/250)⟩⟩, ⟨.polynomial 23, [2, 18, 1, 76, 46, 74, 54], ⟨27, true, (3199/25000)⟩⟩, ⟨.polynomial 99, [70, 27, 62, 76, 11, 73, 33], ⟨45, true, (219501/500000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (219501/500000)⟩, ⟨27, true, (3199/25000)⟩, ⟨679, true, (29/250)⟩, ⟨579, true, (137951/1000000)⟩, ⟨357, true, (71789/250000)⟩, ⟨457, true, (1433/12500)⟩, ⟨357, true, (244821/1000000)⟩, ⟨347, true, (102403/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨45, true, (219501/500000)⟩, ⟨27, true, (3199/25000)⟩, ⟨679, true, (29/250)⟩, ⟨347, true, (102403/250000)⟩, ⟨279, true, (91793/250000)⟩, ⟨257, true, (17497/125000)⟩, ⟨346, true, (145421/500000)⟩, ⟨236, true, (286011/1000000)⟩, ⟨56, true, (166809/1000000)⟩, ⟨349, true, (358309/500000)⟩, ⟨279, false, (196557/500000)⟩, ⟨249, true, (790583/1000000)⟩, ⟨467, false, (169787/1000000)⟩, ⟨49, true, (46589/62500)⟩, ⟨347, false, (54819/125000)⟩, ⟨67, false, (10457/62500)⟩, ⟨267, true, (61943/500000)⟩, ⟨269, false, (402151/1000000)⟩, ⟨69, false, (423927/1000000)⟩, ⟨469, true, (322403/1000000)⟩, ⟨379, true, (294779/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 7, 8, 12, 13, 15, 16, 21, 22, 23, 24, 27, 32, 37, 42, 44, 46, 47, 48, 59, 60, 62, 65, 68, 69, 71, 73, 74, 76, 77] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 100, [16, 13, 2, 31, 4, 29, 17], ⟨47, true, (36089/100000)⟩⟩, ⟨.polynomial 101, [7, 29, 27, 1, 4, 9, 13], ⟨35, true, (200549/250000)⟩⟩, ⟨.polynomial 25, [26, 0, 22, 2, 11, 30, 24], ⟨347, true, (205047/500000)⟩⟩, ⟨.polynomial 25, [27, 1, 23, 3, 12, 31, 17], ⟨59, true, (617163/1000000)⟩⟩, ⟨.polynomial 75, [30, 0, 24, 12, 29, 32, 27], ⟨679, true, (32863/250000)⟩⟩, ⟨.polynomial 76, [0, 5, 29, 13, 24, 33, 27], ⟨467, true, (39093/250000)⟩⟩, ⟨.polynomial 102, [35, 11, 0, 36, 5, 33, 21], ⟨245, true, (440719/1000000)⟩⟩, ⟨.polynomial 27, [19, 28, 33, 0, 4, 34, 12], ⟨346, false, (174037/500000)⟩⟩]
def state23 : List Endpoint := [⟨346, false, (174037/500000)⟩, ⟨245, true, (440719/1000000)⟩, ⟨467, true, (39093/250000)⟩, ⟨679, true, (32863/250000)⟩, ⟨59, true, (617163/1000000)⟩, ⟨347, true, (205047/500000)⟩, ⟨35, true, (200549/250000)⟩, ⟨47, true, (36089/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [37, 12, 27, 9, 21, 24, 26], ⟨247, true, (395703/1000000)⟩⟩, ⟨.polynomial 79, [19, 1, 33, 16, 20, 35, 34], ⟨247, false, (394727/1000000)⟩⟩]
def state24 : List Endpoint := [⟨247, false, (394727/1000000)⟩, ⟨247, true, (395703/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  exact false_of_endpoints (index := areaIndex (2,4,7))
    (l := 1) (u := 0) (low := (395703/1000000)) (high := (394727/1000000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmpm
