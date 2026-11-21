module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppm

/-! The scalar contradiction of the BC/FS route Rmmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmpmp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62821505671/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4482952096939/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((98287480959/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-861597/31500500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((775814954921/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6765771750647/345125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((198897501101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1426113926231/690250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (776087775523/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (776087775523/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-776087775523/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5194437501237/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5194437501237/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(1,[256, 38]), (-1,[568, 23]), (-1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 6 8
def clause : Clause := [[(-1,[236, 58]), (-1,[368, 25]), (-1,[268, 35]), (1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 8 9
def clause : Clause := [[(-1,[238, 59]), (-1,[389, 25]), (1,[289, 35]), (-1,[239, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(-1,[36, 289]), (-1,[369, 28]), (1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (1026169/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(1,[246, 38]), (-1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (81/200) (38/125) (38/125) (1026169/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (81/200) (10353951237/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,5,4) false (10353951237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 4 true
              [(1,[3, 4]), (-1,[1, 3]), (-1,[]), (1,[1])] ((-10353951237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [45, 40, 43, 41, 9], ⟨128, true, (119469/500000)⟩⟩, ⟨.polynomial 1, [56, 34, 53, 36, 16], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 2, [58, 32, 55, 36, 15], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 3, [58, 33, 56, 34, 16], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 4, [47, 36, 46, 37, 13], ⟨389, true, (43/320)⟩⟩, ⟨.polynomial 5, [50, 3, 48, 36, 13], ⟨138, true, (116897/500000)⟩⟩, ⟨.polynomial 6, [40, 31, 39, 33, 11], ⟨148, true, (7083/50000)⟩⟩, ⟨.polynomial 7, [62, 34, 57, 42, 11], ⟨45, true, (41583/200000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (41583/200000)⟩, ⟨148, true, (7083/50000)⟩, ⟨138, true, (116897/500000)⟩, ⟨389, true, (43/320)⟩, ⟨356, true, (149273/1000000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨128, true, (119469/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 31, 57, 39, 19], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 9, [61, 34, 57, 42, 12], ⟨48, true, (98491/1000000)⟩⟩, ⟨.polynomial 10, [53, 32, 9, 8, 11], ⟨258, true, (18487/125000)⟩⟩, ⟨.polynomial 11, [31, 74, 48, 66, 0, 64, 23], ⟨256, true, (127381/1000000)⟩⟩, ⟨.polynomial 12, [56, 60, 41, 73, 49, 67, 18], ⟨56, true, (12371/62500)⟩⟩, ⟨.polynomial 13, [56, 60, 8, 74, 55, 61, 27], ⟨289, true, (185177/1000000)⟩⟩, ⟨.polynomial 14, [36, 65, 8, 61, 12, 60, 18], ⟨89, true, (86989/500000)⟩⟩, ⟨.polynomial 15, [46, 74, 65, 59, 69, 3, 29], ⟨126, true, (2527/20000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (2527/20000)⟩, ⟨89, true, (86989/500000)⟩, ⟨289, true, (185177/1000000)⟩, ⟨56, true, (12371/62500)⟩, ⟨256, true, (127381/1000000)⟩, ⟨258, true, (18487/125000)⟩, ⟨48, true, (98491/1000000)⟩, ⟨357, true, (149273/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 53, 14, 75, 64, 60, 28], ⟨256, true, (70263/500000)⟩⟩, ⟨.polynomial 17, [51, 54, 10, 61, 50, 1, 18], ⟨246, true, (95079/1000000)⟩⟩, ⟨.polynomial 18, [72, 55, 48, 76, 71, 17, 24], ⟨16, true, (65547/500000)⟩⟩, ⟨.polynomial 19, [72, 5, 47, 77, 70, 56, 25], ⟨69, true, (59779/500000)⟩⟩, ⟨.polynomial 20, [82, 50, 2, 74, 79, 54, 27], ⟨46, true, (12447/100000)⟩⟩, ⟨.polynomial 21, [84, 41, 76, 58, 82, 50, 29], ⟨68, true, (49177/500000)⟩⟩, ⟨.polynomial 22, [75, 1, 19], ⟨34, true, (318969/1000000)⟩⟩, ⟨.polynomial 23, [76, 4, 53], ⟨13, true, (158547/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (158547/500000)⟩, ⟨34, true, (318969/1000000)⟩, ⟨68, true, (49177/500000)⟩, ⟨46, true, (12447/100000)⟩, ⟨69, true, (59779/500000)⟩, ⟨16, true, (65547/500000)⟩, ⟨246, true, (95079/1000000)⟩, ⟨256, true, (70263/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 2, 53], ⟨38, true, (142177/500000)⟩⟩, ⟨.polynomial 25, [78, 5, 53], ⟨39, true, (152779/500000)⟩⟩, ⟨.polynomial 26, [70, 9, 22], ⟨235, true, (382799/1000000)⟩⟩, ⟨.polynomial 27, [71, 11, 57], ⟨123, true, (6247/20000)⟩⟩, ⟨.polynomial 28, [83, 40], ⟨58, true, (119193/500000)⟩⟩, ⟨.polynomial 29, [56], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 30, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [45, 27, 18, 84, 41, 33], ⟨569, false, (131451/200000)⟩⟩]
def state3 : List Endpoint := [⟨569, false, (131451/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨58, true, (119193/500000)⟩, ⟨123, true, (6247/20000)⟩, ⟨235, true, (382799/1000000)⟩, ⟨39, true, (152779/500000)⟩, ⟨38, true, (142177/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [45, 62, 13, 85, 9, 66], ⟨346, true, (106583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [46, 63, 14, 86, 44, 37], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [47, 64, 15, 87, 5, 32, 56], ⟨568, true, (29133/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 31, 18, 79, 95, 11, 85], ⟨16, true, (157793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [42, 65, 73, 80, 98, 13, 26], ⟨46, true, (159143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [43, 66, 74, 81, 98, 92, 8], ⟨56, true, (263947/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [44, 67, 75, 82, 95, 12, 23], ⟨69, true, (77993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [45, 68, 76, 83, 78, 30, 58], ⟨567, true, (4203/40000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (4203/40000)⟩, ⟨69, true, (77993/500000)⟩, ⟨56, true, (263947/1000000)⟩, ⟨46, true, (159143/1000000)⟩, ⟨16, true, (157793/1000000)⟩, ⟨568, true, (29133/200000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨346, true, (106583/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (4203/40000)⟩, ⟨69, true, (77993/500000)⟩, ⟨56, true, (263947/1000000)⟩, ⟨46, true, (159143/1000000)⟩, ⟨16, true, (157793/1000000)⟩, ⟨568, true, (29133/200000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨346, true, (106583/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (6247/20000)⟩, ⟨235, true, (382799/1000000)⟩, ⟨38, true, (142177/500000)⟩, ⟨246, true, (95079/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 22, 31, 32, 33, 36, 40, 41, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 83, 84, 86, 87, 89, 90, 93, 95, 97, 99, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 31, 33, 0, 57, 4, 54], ⟨17, true, (64243/500000)⟩⟩, ⟨.polynomial 31, [13, 24], ⟨258, true, (110561/500000)⟩⟩, ⟨.polynomial 32, [60, 5, 9], ⟨34, true, (179363/500000)⟩⟩, ⟨.polynomial 33, [61, 7, 46], ⟨13, true, (343793/1000000)⟩⟩, ⟨.polynomial 34, [62, 5, 45], ⟨39, true, (170993/500000)⟩⟩, ⟨.polynomial 35, [61, 4, 41], ⟨15, true, (157243/500000)⟩⟩, ⟨.polynomial 36, [59, 20, 13], ⟨234, true, (147331/500000)⟩⟩, ⟨.polynomial 2, [4, 50, 65, 53, 35], ⟨346, true, (22437/200000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (22437/200000)⟩, ⟨234, true, (147331/500000)⟩, ⟨15, true, (157243/500000)⟩, ⟨39, true, (170993/500000)⟩, ⟨13, true, (343793/1000000)⟩, ⟨34, true, (179363/500000)⟩, ⟨258, true, (110561/500000)⟩, ⟨17, true, (64243/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 37, [20, 53, 60, 55, 34], ⟨358, true, (2123/20000)⟩⟩, ⟨.polynomial 5, [20, 0, 61, 53, 34], ⟨138, true, (7509/31250)⟩⟩, ⟨.polynomial 38, [57, 0, 55, 54, 20], ⟨358, true, (109481/1000000)⟩⟩, ⟨.polynomial 39, [8, 49, 27, 56, 33], ⟨48, true, (28011/250000)⟩⟩, ⟨.polynomial 40, [5, 29, 63, 57, 22], ⟨248, true, (23761/200000)⟩⟩, ⟨.polynomial 7, [72, 53, 7, 60, 34], ⟨45, true, (42583/200000)⟩⟩, ⟨.polynomial 41, [10, 54, 8, 60, 35], ⟨14, true, (266379/1000000)⟩⟩, ⟨.polynomial 11, [20, 80, 64, 74, 13, 73, 42], ⟨256, true, (4631/31250)⟩⟩]
def state6 : List Endpoint := [⟨256, true, (4631/31250)⟩, ⟨14, true, (266379/1000000)⟩, ⟨45, true, (42583/200000)⟩, ⟨248, true, (23761/200000)⟩, ⟨48, true, (28011/250000)⟩, ⟨358, true, (109481/1000000)⟩, ⟨138, true, (7509/31250)⟩, ⟨358, true, (2123/20000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [51, 11, 6, 71, 5, 70, 37], ⟨89, true, (98481/500000)⟩⟩, ⟨.polynomial 15, [61, 78, 11, 70, 13, 1, 46], ⟨126, true, (29539/200000)⟩⟩, ⟨.polynomial 17, [64, 67, 35, 71, 63, 0, 38], ⟨246, true, (24489/250000)⟩⟩, ⟨.polynomial 42, [78, 36, 8, 4, 32, 59, 29], ⟨58, true, (254551/1000000)⟩⟩, ⟨.polynomial 43, [32, 37, 9, 71, 72, 60, 30], ⟨258, true, (127439/500000)⟩⟩, ⟨.polynomial 21, [86, 26, 80, 70, 84, 63, 46], ⟨68, true, (52429/500000)⟩⟩, ⟨.polynomial 44, [16, 53, 26, 55, 24, 54, 28], ⟨79, true, (94769/1000000)⟩⟩, ⟨.polynomial 22, [81, 26, 15], ⟨34, true, (45541/125000)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (45541/125000)⟩, ⟨79, true, (94769/1000000)⟩, ⟨68, true, (52429/500000)⟩, ⟨258, true, (127439/500000)⟩, ⟨58, true, (254551/1000000)⟩, ⟨246, true, (24489/250000)⟩, ⟨126, true, (29539/200000)⟩, ⟨89, true, (98481/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [82, 2, 66], ⟨38, true, (145429/500000)⟩⟩, ⟨.polynomial 45, [81, 2, 58], ⟨59, true, (280769/1000000)⟩⟩, ⟨.polynomial 26, [79, 10, 44], ⟨235, true, (78093/200000)⟩⟩, ⟨.polynomial 27, [80, 9, 70], ⟨123, true, (66739/200000)⟩⟩, ⟨.polynomial 46, [37], ⟨149, true, (1/5)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 72, 33, 87, 5, 75], ⟨346, true, (4519/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 48, 14, 83, 92, 26, 24], ⟨16, true, (10607/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 74, 13, 84, 18, 76, 48], ⟨468, true, (25873/250000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (25873/250000)⟩, ⟨16, true, (10607/62500)⟩, ⟨346, true, (4519/40000)⟩, ⟨149, true, (1/5)⟩, ⟨123, true, (66739/200000)⟩, ⟨235, true, (78093/200000)⟩, ⟨59, true, (280769/1000000)⟩, ⟨38, true, (145429/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [56, 75, 14, 85, 11, 21, 67], ⟨568, true, (2404/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [56, 75, 82, 86, 97, 9, 21], ⟨46, true, (176613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [57, 76, 83, 87, 97, 93, 14], ⟨56, true, (53483/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [58, 77, 84, 88, 95, 30, 18], ⟨69, true, (33747/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 67, 69, 36, 30, 5, 90], ⟨17, true, (67597/500000)⟩⟩, ⟨.polynomial 32, [95, 3, 7], ⟨34, true, (95647/250000)⟩⟩, ⟨.polynomial 33, [96, 7, 81], ⟨13, true, (5558/15625)⟩⟩, ⟨.polynomial 34, [97, 3, 80], ⟨39, true, (70947/200000)⟩⟩]
def state9 : List Endpoint := [⟨39, true, (70947/200000)⟩, ⟨13, true, (5558/15625)⟩, ⟨34, true, (95647/250000)⟩, ⟨17, true, (67597/500000)⟩, ⟨69, true, (33747/200000)⟩, ⟨56, true, (53483/200000)⟩, ⟨46, true, (176613/1000000)⟩, ⟨568, true, (2404/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨39, true, (70947/200000)⟩, ⟨13, true, (5558/15625)⟩, ⟨34, true, (95647/250000)⟩, ⟨17, true, (67597/500000)⟩, ⟨56, true, (53483/200000)⟩, ⟨46, true, (176613/1000000)⟩, ⟨568, true, (2404/15625)⟩, ⟨468, true, (25873/250000)⟩, ⟨16, true, (10607/62500)⟩, ⟨346, true, (4519/40000)⟩, ⟨149, true, (1/5)⟩, ⟨123, true, (66739/200000)⟩, ⟨235, true, (78093/200000)⟩, ⟨59, true, (280769/1000000)⟩, ⟨38, true, (145429/500000)⟩, ⟨258, true, (127439/500000)⟩, ⟨246, true, (24489/250000)⟩, ⟨45, true, (42583/200000)⟩, ⟨358, true, (109481/1000000)⟩, ⟨567, true, (4203/40000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 26, 29, 40, 46, 48, 50, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 35, [60, 3, 41], ⟨15, true, (160597/500000)⟩⟩, ⟨.polynomial 36, [59, 17, 10], ⟨234, true, (303931/1000000)⟩⟩, ⟨.polynomial 2, [4, 50, 63, 53, 35], ⟨346, true, (28887/250000)⟩⟩, ⟨.polynomial 5, [14, 21, 60, 52, 34], ⟨138, true, (244773/1000000)⟩⟩, ⟨.polynomial 38, [56, 0, 54, 53, 26], ⟨358, true, (441/4000)⟩⟩, ⟨.polynomial 39, [7, 48, 22, 55, 33], ⟨48, true, (117751/1000000)⟩⟩, ⟨.polynomial 40, [4, 30, 62, 56, 28], ⟨248, true, (60313/500000)⟩⟩, ⟨.polynomial 7, [69, 52, 6, 59, 34], ⟨45, true, (10693/50000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (10693/50000)⟩, ⟨248, true, (60313/500000)⟩, ⟨48, true, (117751/1000000)⟩, ⟨358, true, (441/4000)⟩, ⟨138, true, (244773/1000000)⟩, ⟨346, true, (28887/250000)⟩, ⟨234, true, (303931/1000000)⟩, ⟨15, true, (160597/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 41, [9, 53, 7, 59, 35], ⟨14, true, (273521/1000000)⟩⟩, ⟨.polynomial 47, [16, 77, 63, 11, 2, 70, 41], ⟨246, true, (50147/500000)⟩⟩, ⟨.polynomial 11, [16, 78, 64, 72, 25, 71, 42], ⟨256, true, (77563/500000)⟩⟩, ⟨.polynomial 14, [51, 11, 7, 24, 6, 70, 38], ⟨89, true, (203023/1000000)⟩⟩, ⟨.polynomial 15, [61, 76, 11, 70, 13, 1, 46], ⟨126, true, (38309/250000)⟩⟩, ⟨.polynomial 42, [75, 37, 8, 4, 27, 58, 35], ⟨58, true, (64611/250000)⟩⟩, ⟨.polynomial 43, [26, 38, 9, 70, 71, 59, 36], ⟨258, true, (32111/125000)⟩⟩, ⟨.polynomial 21, [83, 21, 77, 69, 81, 62, 46], ⟨68, true, (10587/100000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (10587/100000)⟩, ⟨258, true, (32111/125000)⟩, ⟨58, true, (64611/250000)⟩, ⟨126, true, (38309/250000)⟩, ⟨89, true, (203023/1000000)⟩, ⟨256, true, (77563/500000)⟩, ⟨246, true, (50147/500000)⟩, ⟨14, true, (273521/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 44, [15, 52, 24, 54, 20, 53, 36], ⟨79, true, (97613/1000000)⟩⟩, ⟨.polynomial 22, [78, 22, 14], ⟨34, true, (385161/1000000)⟩⟩, ⟨.polynomial 24, [79, 2, 65], ⟨38, true, (29187/100000)⟩⟩, ⟨.polynomial 45, [79, 2, 57], ⟨59, true, (283613/1000000)⟩⟩, ⟨.polynomial 26, [78, 9, 45], ⟨235, true, (397399/1000000)⟩⟩, ⟨.polynomial 27, [79, 8, 69], ⟨123, true, (84809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 70, 30, 83, 4, 73], ⟨346, true, (11591/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 71, 31, 84, 9, 18, 63], ⟨568, true, (15491/100000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (15491/100000)⟩, ⟨346, true, (11591/100000)⟩, ⟨123, true, (84809/250000)⟩, ⟨235, true, (397399/1000000)⟩, ⟨59, true, (283613/1000000)⟩, ⟨38, true, (29187/100000)⟩, ⟨34, true, (385161/1000000)⟩, ⟨79, true, (97613/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 49, 13, 82, 89, 25, 23], ⟨16, true, (87653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 73, 12, 83, 18, 75, 49], ⟨468, true, (103749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [55, 73, 80, 84, 93, 8, 20], ⟨46, true, (184341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [56, 74, 81, 85, 93, 89, 13], ⟨56, true, (268251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [57, 75, 82, 86, 91, 28, 16], ⟨69, true, (172771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [50, 65, 67, 48, 28, 4, 88], ⟨17, true, (27387/200000)⟩⟩, ⟨.polynomial 32, [91, 3, 7], ⟨34, true, (393251/1000000)⟩⟩, ⟨.polynomial 33, [92, 6, 79], ⟨13, true, (180653/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (180653/500000)⟩, ⟨34, true, (393251/1000000)⟩, ⟨17, true, (27387/200000)⟩, ⟨69, true, (172771/1000000)⟩, ⟨56, true, (268251/1000000)⟩, ⟨46, true, (184341/1000000)⟩, ⟨468, true, (103749/1000000)⟩, ⟨16, true, (87653/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨13, true, (180653/500000)⟩, ⟨34, true, (393251/1000000)⟩, ⟨17, true, (27387/200000)⟩, ⟨69, true, (172771/1000000)⟩, ⟨56, true, (268251/1000000)⟩, ⟨46, true, (184341/1000000)⟩, ⟨468, true, (103749/1000000)⟩, ⟨16, true, (87653/500000)⟩, ⟨568, true, (15491/100000)⟩, ⟨346, true, (11591/100000)⟩, ⟨123, true, (84809/250000)⟩, ⟨235, true, (397399/1000000)⟩, ⟨59, true, (283613/1000000)⟩, ⟨38, true, (29187/100000)⟩, ⟨258, true, (32111/125000)⟩, ⟨246, true, (50147/500000)⟩, ⟨45, true, (10693/50000)⟩, ⟨358, true, (441/4000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 22, 24, 27, 42, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [60, 3, 45], ⟨39, true, (358771/1000000)⟩⟩, ⟨.polynomial 35, [60, 3, 41], ⟨15, true, (64587/200000)⟩⟩, ⟨.polynomial 36, [59, 17, 11], ⟨234, true, (77301/250000)⟩⟩, ⟨.polynomial 2, [4, 50, 63, 53, 35], ⟨346, true, (2341/20000)⟩⟩, ⟨.polynomial 5, [14, 21, 60, 52, 34], ⟨138, true, (9837/40000)⟩⟩, ⟨.polynomial 38, [56, 0, 54, 53, 26], ⟨358, true, (110447/1000000)⟩⟩, ⟨.polynomial 39, [7, 48, 22, 55, 33], ⟨48, true, (60023/500000)⟩⟩, ⟨.polynomial 40, [4, 30, 62, 56, 28], ⟨248, true, (60831/500000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (60831/500000)⟩, ⟨48, true, (60023/500000)⟩, ⟨358, true, (110447/1000000)⟩, ⟨138, true, (9837/40000)⟩, ⟨346, true, (2341/20000)⟩, ⟨234, true, (77301/250000)⟩, ⟨15, true, (64587/200000)⟩, ⟨39, true, (358771/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [69, 52, 6, 59, 34], ⟨45, true, (42821/200000)⟩⟩, ⟨.polynomial 41, [9, 53, 7, 59, 35], ⟨14, true, (27617/100000)⟩⟩, ⟨.polynomial 47, [16, 77, 63, 11, 2, 70, 41], ⟨246, true, (10227/100000)⟩⟩, ⟨.polynomial 11, [19, 78, 64, 72, 25, 71, 42], ⟨256, true, (155633/1000000)⟩⟩, ⟨.polynomial 14, [51, 11, 7, 24, 6, 70, 38], ⟨89, true, (25687/125000)⟩⟩, ⟨.polynomial 15, [61, 76, 11, 70, 13, 1, 46], ⟨126, true, (154619/1000000)⟩⟩, ⟨.polynomial 42, [75, 37, 8, 4, 27, 58, 35], ⟨58, true, (64829/250000)⟩⟩, ⟨.polynomial 43, [26, 38, 9, 70, 71, 59, 36], ⟨258, true, (12919/50000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (12919/50000)⟩, ⟨58, true, (64829/250000)⟩, ⟨126, true, (154619/1000000)⟩, ⟨89, true, (25687/125000)⟩, ⟨256, true, (155633/1000000)⟩, ⟨246, true, (10227/100000)⟩, ⟨14, true, (27617/100000)⟩, ⟨45, true, (42821/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [83, 24, 77, 69, 81, 62, 46], ⟨68, true, (53/500)⟩⟩, ⟨.polynomial 44, [15, 52, 24, 54, 21, 53, 36], ⟨79, true, (19733/200000)⟩⟩, ⟨.polynomial 22, [78, 23, 14], ⟨34, true, (394391/1000000)⟩⟩, ⟨.polynomial 24, [79, 2, 65], ⟨38, true, (73/250)⟩⟩, ⟨.polynomial 45, [79, 2, 57], ⟨59, true, (56933/200000)⟩⟩, ⟨.polynomial 26, [78, 9, 45], ⟨235, true, (198953/500000)⟩⟩, ⟨.polynomial 27, [79, 8, 69], ⟨123, true, (340619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 19, 28, 83, 82, 45, 66], ⟨567, true, (105553/1000000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (105553/1000000)⟩, ⟨123, true, (340619/1000000)⟩, ⟨235, true, (198953/500000)⟩, ⟨59, true, (56933/200000)⟩, ⟨38, true, (73/250)⟩, ⟨34, true, (394391/1000000)⟩, ⟨79, true, (19733/200000)⟩, ⟨68, true, (53/500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [56, 71, 31, 84, 5, 74], ⟨346, true, (117211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 72, 32, 85, 10, 19, 64], ⟨568, true, (6207/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 50, 14, 83, 90, 26, 24], ⟨16, true, (88427/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [56, 74, 13, 84, 19, 76, 50], ⟨468, true, (20779/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [56, 74, 81, 85, 94, 9, 21], ⟨46, true, (187631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [57, 75, 82, 86, 94, 90, 14], ⟨56, true, (134219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [58, 76, 83, 87, 92, 29, 17], ⟨69, true, (21771/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [51, 66, 68, 7, 29, 4, 89], ⟨17, true, (687/5000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (687/5000)⟩, ⟨69, true, (21771/125000)⟩, ⟨56, true, (134219/500000)⟩, ⟨46, true, (187631/1000000)⟩, ⟨468, true, (20779/200000)⟩, ⟨16, true, (88427/500000)⟩, ⟨568, true, (6207/40000)⟩, ⟨346, true, (117211/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (687/5000)⟩, ⟨69, true, (21771/125000)⟩, ⟨56, true, (134219/500000)⟩, ⟨46, true, (187631/1000000)⟩, ⟨468, true, (20779/200000)⟩, ⟨16, true, (88427/500000)⟩, ⟨568, true, (6207/40000)⟩, ⟨346, true, (117211/1000000)⟩, ⟨123, true, (340619/1000000)⟩, ⟨235, true, (198953/500000)⟩, ⟨59, true, (56933/200000)⟩, ⟨38, true, (73/250)⟩, ⟨258, true, (12919/50000)⟩, ⟨246, true, (10227/100000)⟩, ⟨45, true, (42821/200000)⟩, ⟨358, true, (110447/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 21, 23, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [58, 3, 7], ⟨34, true, (198921/500000)⟩⟩, ⟨.polynomial 33, [59, 6, 46], ⟨13, true, (181427/500000)⟩⟩, ⟨.polynomial 34, [60, 3, 45], ⟨39, true, (45021/125000)⟩⟩, ⟨.polynomial 35, [60, 3, 41], ⟨15, true, (1617/5000)⟩⟩, ⟨.polynomial 36, [59, 17, 11], ⟨234, true, (312481/1000000)⟩⟩, ⟨.polynomial 2, [4, 50, 63, 53, 35], ⟨346, true, (117697/1000000)⟩⟩, ⟨.polynomial 5, [14, 21, 60, 52, 34], ⟨138, true, (246217/1000000)⟩⟩, ⟨.polynomial 38, [56, 0, 54, 53, 26], ⟨358, true, (110497/1000000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (110497/1000000)⟩, ⟨138, true, (246217/1000000)⟩, ⟨346, true, (117697/1000000)⟩, ⟨234, true, (312481/1000000)⟩, ⟨15, true, (1617/5000)⟩, ⟨39, true, (45021/125000)⟩, ⟨13, true, (181427/500000)⟩, ⟨34, true, (198921/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [7, 48, 22, 55, 33], ⟨48, true, (60501/500000)⟩⟩, ⟨.polynomial 40, [4, 30, 62, 56, 28], ⟨248, true, (61153/500000)⟩⟩, ⟨.polynomial 7, [69, 52, 6, 59, 34], ⟨45, true, (214171/1000000)⟩⟩, ⟨.polynomial 41, [9, 53, 7, 59, 35], ⟨14, true, (55379/200000)⟩⟩, ⟨.polynomial 47, [16, 77, 63, 11, 2, 70, 41], ⟨246, true, (103159/1000000)⟩⟩, ⟨.polynomial 11, [19, 78, 64, 72, 25, 71, 42], ⟨256, true, (155923/1000000)⟩⟩, ⟨.polynomial 14, [51, 11, 7, 24, 6, 70, 38], ⟨89, true, (3224/15625)⟩⟩, ⟨.polynomial 15, [61, 76, 11, 70, 13, 1, 46], ⟨126, true, (19383/125000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (19383/125000)⟩, ⟨89, true, (3224/15625)⟩, ⟨256, true, (155923/1000000)⟩, ⟨246, true, (103159/1000000)⟩, ⟨14, true, (55379/200000)⟩, ⟨45, true, (214171/1000000)⟩, ⟨248, true, (61153/500000)⟩, ⟨48, true, (60501/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [75, 37, 8, 4, 27, 58, 35], ⟨58, true, (32437/125000)⟩⟩, ⟨.polynomial 43, [26, 38, 9, 70, 71, 59, 36], ⟨258, true, (16157/62500)⟩⟩, ⟨.polynomial 21, [83, 24, 77, 69, 81, 62, 46], ⟨68, true, (106033/1000000)⟩⟩, ⟨.polynomial 44, [15, 52, 24, 54, 21, 53, 36], ⟨79, true, (24737/250000)⟩⟩, ⟨.polynomial 22, [78, 23, 14], ⟨34, true, (49791/125000)⟩⟩, ⟨.polynomial 24, [79, 2, 65], ⟨38, true, (292033/1000000)⟩⟩, ⟨.polynomial 45, [79, 2, 57], ⟨59, true, (71237/250000)⟩⟩, ⟨.polynomial 26, [78, 9, 45], ⟨235, true, (99549/250000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (99549/250000)⟩, ⟨59, true, (71237/250000)⟩, ⟨38, true, (292033/1000000)⟩, ⟨34, true, (49791/125000)⟩, ⟨79, true, (24737/250000)⟩, ⟨68, true, (106033/1000000)⟩, ⟨258, true, (16157/62500)⟩, ⟨58, true, (32437/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [79, 8, 69], ⟨123, true, (42633/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 19, 28, 83, 82, 45, 66], ⟨567, true, (105777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [56, 71, 31, 84, 5, 74], ⟨346, true, (58883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 72, 32, 85, 10, 19, 64], ⟨568, true, (38809/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 50, 14, 83, 90, 26, 24], ⟨16, true, (35467/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [56, 74, 13, 84, 19, 76, 50], ⟨468, true, (51993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [56, 74, 81, 85, 94, 9, 21], ⟨46, true, (94511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [57, 75, 82, 86, 94, 90, 14], ⟨56, true, (67119/250000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (67119/250000)⟩, ⟨46, true, (94511/500000)⟩, ⟨468, true, (51993/500000)⟩, ⟨16, true, (35467/200000)⟩, ⟨568, true, (38809/250000)⟩, ⟨346, true, (58883/500000)⟩, ⟨567, true, (105777/1000000)⟩, ⟨123, true, (42633/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [58, 76, 83, 87, 92, 29, 17], ⟨69, true, (21831/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [51, 66, 68, 7, 29, 4, 89], ⟨17, true, (68767/500000)⟩⟩, ⟨.polynomial 32, [92, 3, 7], ⟨34, true, (99947/250000)⟩⟩, ⟨.polynomial 33, [93, 6, 80], ⟨13, true, (72667/200000)⟩⟩, ⟨.polynomial 34, [94, 3, 79], ⟨39, true, (45081/125000)⟩⟩, ⟨.polynomial 35, [94, 3, 75], ⟨15, true, (161767/500000)⟩⟩, ⟨.polynomial 36, [93, 25, 11], ⟨234, true, (12557/40000)⟩⟩, ⟨.polynomial 2, [4, 84, 97, 87, 69], ⟨346, true, (117971/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (117971/1000000)⟩, ⟨234, true, (12557/40000)⟩, ⟨15, true, (161767/500000)⟩, ⟨39, true, (45081/125000)⟩, ⟨13, true, (72667/200000)⟩, ⟨34, true, (99947/250000)⟩, ⟨17, true, (68767/500000)⟩, ⟨69, true, (21831/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨346, true, (117971/1000000)⟩, ⟨234, true, (12557/40000)⟩, ⟨15, true, (161767/500000)⟩, ⟨39, true, (45081/125000)⟩, ⟨13, true, (72667/200000)⟩, ⟨34, true, (99947/250000)⟩, ⟨56, true, (67119/250000)⟩, ⟨46, true, (94511/500000)⟩, ⟨468, true, (51993/500000)⟩, ⟨16, true, (35467/200000)⟩, ⟨568, true, (38809/250000)⟩, ⟨123, true, (42633/125000)⟩, ⟨235, true, (99549/250000)⟩, ⟨59, true, (71237/250000)⟩, ⟨38, true, (292033/1000000)⟩, ⟨258, true, (16157/62500)⟩, ⟨45, true, (214171/1000000)⟩, ⟨358, true, (110497/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 29, 32, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [11, 17, 56, 48, 30], ⟨138, true, (49261/200000)⟩⟩, ⟨.polynomial 38, [52, 0, 50, 49, 22], ⟨358, true, (6907/62500)⟩⟩, ⟨.polynomial 39, [7, 44, 18, 51, 29], ⟨48, true, (607/5000)⟩⟩, ⟨.polynomial 40, [4, 26, 58, 52, 24], ⟨248, true, (122589/1000000)⟩⟩, ⟨.polynomial 7, [65, 48, 6, 55, 30], ⟨45, true, (21419/100000)⟩⟩, ⟨.polynomial 41, [9, 49, 7, 55, 31], ⟨14, true, (55423/200000)⟩⟩, ⟨.polynomial 47, [14, 73, 59, 11, 2, 66, 37], ⟨246, true, (103543/1000000)⟩⟩, ⟨.polynomial 11, [17, 74, 60, 68, 22, 67, 38], ⟨256, true, (31191/200000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (31191/200000)⟩, ⟨246, true, (103543/1000000)⟩, ⟨14, true, (55423/200000)⟩, ⟨45, true, (21419/100000)⟩, ⟨248, true, (122589/1000000)⟩, ⟨48, true, (607/5000)⟩, ⟨358, true, (6907/62500)⟩, ⟨138, true, (49261/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [47, 11, 7, 21, 6, 66, 34], ⟨89, true, (103299/500000)⟩⟩, ⟨.polynomial 15, [57, 72, 11, 66, 13, 1, 42], ⟨126, true, (155177/1000000)⟩⟩, ⟨.polynomial 42, [71, 33, 8, 4, 24, 54, 31], ⟨58, true, (259549/1000000)⟩⟩, ⟨.polynomial 43, [23, 34, 9, 66, 67, 55, 32], ⟨258, true, (258579/1000000)⟩⟩, ⟨.polynomial 21, [79, 22, 73, 65, 77, 58, 42], ⟨68, true, (106041/1000000)⟩⟩, ⟨.polynomial 44, [15, 48, 22, 50, 19, 49, 32], ⟨79, true, (12379/125000)⟩⟩, ⟨.polynomial 22, [74, 21, 14], ⟨34, true, (399993/1000000)⟩⟩, ⟨.polynomial 24, [75, 2, 61], ⟨38, true, (292041/1000000)⟩⟩]
def state24 : List Endpoint := [⟨38, true, (292041/1000000)⟩, ⟨34, true, (399993/1000000)⟩, ⟨79, true, (12379/125000)⟩, ⟨68, true, (106041/1000000)⟩, ⟨258, true, (258579/1000000)⟩, ⟨58, true, (259549/1000000)⟩, ⟨126, true, (155177/1000000)⟩, ⟨89, true, (103299/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [75, 2, 53], ⟨59, true, (35629/125000)⟩⟩, ⟨.polynomial 26, [74, 9, 41], ⟨235, true, (99557/250000)⟩⟩, ⟨.polynomial 27, [75, 8, 65], ⟨123, true, (341177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 19, 26, 79, 78, 41, 62], ⟨567, true, (6617/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 67, 29, 80, 5, 70], ⟨346, true, (59/500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 68, 30, 81, 10, 19, 60], ⟨568, true, (77627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 46, 14, 79, 86, 26, 24], ⟨16, true, (177463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 70, 13, 80, 19, 72, 46], ⟨468, true, (52013/500000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (52013/500000)⟩, ⟨16, true, (177463/1000000)⟩, ⟨568, true, (77627/500000)⟩, ⟨346, true, (59/500)⟩, ⟨567, true, (6617/62500)⟩, ⟨123, true, (341177/1000000)⟩, ⟨235, true, (99557/250000)⟩, ⟨59, true, (35629/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [52, 70, 77, 81, 90, 9, 21], ⟨46, true, (94803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [53, 71, 78, 82, 90, 86, 14], ⟨56, true, (33561/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [54, 72, 79, 83, 88, 29, 17], ⟨69, true, (174807/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [47, 62, 64, 7, 29, 4, 85], ⟨17, true, (137571/1000000)⟩⟩, ⟨.polynomial 32, [88, 3, 7], ⟨34, true, (200303/500000)⟩⟩, ⟨.polynomial 33, [89, 6, 76], ⟨13, true, (363463/1000000)⟩⟩, ⟨.polynomial 34, [90, 3, 75], ⟨39, true, (360807/1000000)⟩⟩, ⟨.polynomial 35, [90, 3, 71], ⟨15, true, (323571/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (323571/1000000)⟩, ⟨39, true, (360807/1000000)⟩, ⟨13, true, (363463/1000000)⟩, ⟨34, true, (200303/500000)⟩, ⟨17, true, (137571/1000000)⟩, ⟨69, true, (174807/1000000)⟩, ⟨56, true, (33561/125000)⟩, ⟨46, true, (94803/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨15, true, (323571/1000000)⟩, ⟨39, true, (360807/1000000)⟩, ⟨13, true, (363463/1000000)⟩, ⟨34, true, (200303/500000)⟩, ⟨56, true, (33561/125000)⟩, ⟨46, true, (94803/500000)⟩, ⟨468, true, (52013/500000)⟩, ⟨16, true, (177463/1000000)⟩, ⟨568, true, (77627/500000)⟩, ⟨346, true, (59/500)⟩, ⟨123, true, (341177/1000000)⟩, ⟨235, true, (99557/250000)⟩, ⟨59, true, (35629/125000)⟩, ⟨38, true, (292041/1000000)⟩, ⟨258, true, (258579/1000000)⟩, ⟨246, true, (103543/1000000)⟩, ⟨45, true, (21419/100000)⟩, ⟨358, true, (6907/62500)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 25, 27, 30, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [57, 15, 9], ⟨234, true, (314543/1000000)⟩⟩, ⟨.polynomial 2, [4, 48, 61, 51, 33], ⟨346, true, (118087/1000000)⟩⟩, ⟨.polynomial 5, [12, 19, 58, 50, 32], ⟨138, true, (30791/125000)⟩⟩, ⟨.polynomial 38, [54, 0, 52, 51, 24], ⟨358, true, (27629/250000)⟩⟩, ⟨.polynomial 39, [7, 46, 20, 53, 31], ⟨48, true, (60783/500000)⟩⟩, ⟨.polynomial 40, [4, 28, 60, 54, 26], ⟨248, true, (122711/1000000)⟩⟩, ⟨.polynomial 7, [67, 50, 6, 57, 32], ⟨45, true, (42839/200000)⟩⟩, ⟨.polynomial 41, [9, 51, 7, 57, 33], ⟨14, true, (138587/500000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (138587/500000)⟩, ⟨45, true, (42839/200000)⟩, ⟨248, true, (122711/1000000)⟩, ⟨48, true, (60783/500000)⟩, ⟨358, true, (27629/250000)⟩, ⟨138, true, (30791/125000)⟩, ⟨346, true, (118087/1000000)⟩, ⟨234, true, (314543/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [14, 75, 61, 11, 2, 68, 39], ⟨246, true, (20741/200000)⟩⟩, ⟨.polynomial 11, [17, 76, 62, 70, 23, 69, 40], ⟨256, true, (155969/1000000)⟩⟩, ⟨.polynomial 14, [49, 11, 7, 22, 6, 68, 36], ⟨89, true, (5167/25000)⟩⟩, ⟨.polynomial 15, [59, 74, 11, 68, 13, 1, 44], ⟨126, true, (155209/1000000)⟩⟩, ⟨.polynomial 42, [73, 35, 8, 4, 25, 56, 33], ⟨58, true, (129781/500000)⟩⟩, ⟨.polynomial 43, [24, 36, 9, 68, 69, 57, 34], ⟨258, true, (64647/250000)⟩⟩, ⟨.polynomial 21, [81, 22, 75, 67, 79, 60, 44], ⟨68, true, (106043/1000000)⟩⟩, ⟨.polynomial 44, [15, 50, 22, 52, 19, 51, 34], ⟨79, true, (19811/200000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (19811/200000)⟩, ⟨68, true, (106043/1000000)⟩, ⟨258, true, (64647/250000)⟩, ⟨58, true, (129781/500000)⟩, ⟨126, true, (155209/1000000)⟩, ⟨89, true, (5167/25000)⟩, ⟨256, true, (155969/1000000)⟩, ⟨246, true, (20741/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [76, 21, 14], ⟨34, true, (400693/1000000)⟩⟩, ⟨.polynomial 24, [77, 2, 63], ⟨38, true, (292043/1000000)⟩⟩, ⟨.polynomial 45, [77, 2, 55], ⟨59, true, (57011/200000)⟩⟩, ⟨.polynomial 27, [76, 7, 66], ⟨123, true, (341209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 18, 25, 80, 79, 42, 63], ⟨567, true, (13239/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 68, 28, 81, 4, 71], ⟨346, true, (118099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [54, 69, 29, 82, 9, 18, 61], ⟨568, true, (155259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 47, 13, 80, 87, 25, 23], ⟨16, true, (177499/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (177499/1000000)⟩, ⟨568, true, (155259/1000000)⟩, ⟨346, true, (118099/1000000)⟩, ⟨567, true, (13239/125000)⟩, ⟨123, true, (341209/1000000)⟩, ⟨59, true, (57011/200000)⟩, ⟨38, true, (292043/1000000)⟩, ⟨34, true, (400693/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [53, 71, 12, 81, 18, 73, 47], ⟨468, true, (104043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [53, 71, 78, 82, 91, 8, 20], ⟨46, true, (189851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [54, 72, 79, 83, 91, 87, 13], ⟨56, true, (26849/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [55, 73, 80, 84, 89, 28, 16], ⟨69, true, (174859/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [48, 63, 65, 7, 28, 4, 86], ⟨17, true, (137581/1000000)⟩⟩, ⟨.polynomial 32, [89, 3, 7], ⟨34, true, (8019/20000)⟩⟩, ⟨.polynomial 33, [90, 6, 77], ⟨13, true, (363499/1000000)⟩⟩, ⟨.polynomial 34, [91, 3, 76], ⟨39, true, (360859/1000000)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (360859/1000000)⟩, ⟨13, true, (363499/1000000)⟩, ⟨34, true, (8019/20000)⟩, ⟨17, true, (137581/1000000)⟩, ⟨69, true, (174859/1000000)⟩, ⟨56, true, (26849/100000)⟩, ⟨46, true, (189851/1000000)⟩, ⟨468, true, (104043/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨39, true, (360859/1000000)⟩, ⟨13, true, (363499/1000000)⟩, ⟨34, true, (8019/20000)⟩, ⟨17, true, (137581/1000000)⟩, ⟨56, true, (26849/100000)⟩, ⟨46, true, (189851/1000000)⟩, ⟨468, true, (104043/1000000)⟩, ⟨16, true, (177499/1000000)⟩, ⟨568, true, (155259/1000000)⟩, ⟨346, true, (118099/1000000)⟩, ⟨123, true, (341209/1000000)⟩, ⟨59, true, (57011/200000)⟩, ⟨38, true, (292043/1000000)⟩, ⟨258, true, (64647/250000)⟩, ⟨246, true, (20741/200000)⟩, ⟨45, true, (42839/200000)⟩, ⟨358, true, (27629/250000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 23, 25, 28, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [58, 3, 39], ⟨15, true, (323581/1000000)⟩⟩, ⟨.polynomial 36, [57, 15, 10], ⟨234, true, (78701/250000)⟩⟩, ⟨.polynomial 2, [4, 48, 61, 51, 33], ⟨346, true, (23627/200000)⟩⟩, ⟨.polynomial 5, [13, 19, 58, 50, 32], ⟨138, true, (123167/500000)⟩⟩, ⟨.polynomial 38, [54, 0, 52, 51, 24], ⟨358, true, (110517/1000000)⟩⟩, ⟨.polynomial 39, [7, 46, 20, 53, 31], ⟨48, true, (24327/200000)⟩⟩, ⟨.polynomial 40, [4, 28, 60, 54, 26], ⟨248, true, (61381/500000)⟩⟩, ⟨.polynomial 7, [67, 50, 6, 57, 32], ⟨45, true, (214197/1000000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (214197/1000000)⟩, ⟨248, true, (61381/500000)⟩, ⟨48, true, (24327/200000)⟩, ⟨358, true, (110517/1000000)⟩, ⟨138, true, (123167/500000)⟩, ⟨346, true, (23627/200000)⟩, ⟨234, true, (78701/250000)⟩, ⟨15, true, (323581/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [9, 51, 7, 57, 33], ⟨14, true, (27719/100000)⟩⟩, ⟨.polynomial 47, [15, 75, 61, 11, 2, 68, 39], ⟨246, true, (103773/1000000)⟩⟩, ⟨.polynomial 11, [18, 76, 62, 70, 23, 69, 40], ⟨256, true, (38993/250000)⟩⟩, ⟨.polynomial 14, [49, 11, 7, 22, 6, 68, 36], ⟨89, true, (41341/200000)⟩⟩, ⟨.polynomial 15, [59, 74, 11, 68, 13, 1, 44], ⟨126, true, (77609/500000)⟩⟩, ⟨.polynomial 42, [73, 35, 8, 4, 25, 56, 33], ⟨58, true, (129783/500000)⟩⟩, ⟨.polynomial 44, [13, 48, 21, 50, 18, 49, 32], ⟨79, true, (99061/1000000)⟩⟩, ⟨.polynomial 22, [74, 20, 12], ⟨34, true, (200493/500000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (200493/500000)⟩, ⟨79, true, (99061/1000000)⟩, ⟨58, true, (129783/500000)⟩, ⟨126, true, (77609/500000)⟩, ⟨89, true, (41341/200000)⟩, ⟨256, true, (38993/250000)⟩, ⟨246, true, (103773/1000000)⟩, ⟨14, true, (27719/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [74, 1, 52], ⟨59, true, (285061/1000000)⟩⟩, ⟨.polynomial 27, [73, 4, 63], ⟨123, true, (170609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 15, 23, 77, 76, 39, 60], ⟨567, true, (13241/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 65, 26, 78, 3, 68], ⟨346, true, (5907/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [51, 66, 27, 79, 6, 15, 58], ⟨568, true, (7763/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 44, 10, 77, 84, 22, 20], ⟨16, true, (177509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 68, 9, 78, 15, 70, 44], ⟨468, true, (2081/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [50, 68, 75, 79, 88, 7, 17], ⟨46, true, (94977/500000)⟩⟩]
def state33 : List Endpoint := [⟨46, true, (94977/500000)⟩, ⟨468, true, (2081/20000)⟩, ⟨16, true, (177509/1000000)⟩, ⟨568, true, (7763/50000)⟩, ⟨346, true, (5907/50000)⟩, ⟨567, true, (13241/125000)⟩, ⟨123, true, (170609/500000)⟩, ⟨59, true, (285061/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [51, 69, 76, 80, 85, 24, 12], ⟨69, true, (1399/8000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 59, 61, 6, 24, 3, 82], ⟨17, true, (8599/62500)⟩⟩, ⟨.polynomial 32, [85, 2, 6], ⟨34, true, (200547/500000)⟩⟩, ⟨.polynomial 33, [86, 5, 73], ⟨13, true, (363509/1000000)⟩⟩, ⟨.polynomial 34, [87, 3, 72], ⟨39, true, (2887/8000)⟩⟩, ⟨.polynomial 35, [87, 3, 68], ⟨15, true, (5056/15625)⟩⟩, ⟨.polynomial 36, [86, 20, 10], ⟨234, true, (314913/1000000)⟩⟩, ⟨.polynomial 2, [4, 77, 90, 80, 62], ⟨346, true, (23631/200000)⟩⟩]
def state34 : List Endpoint := [⟨346, true, (23631/200000)⟩, ⟨234, true, (314913/1000000)⟩, ⟨15, true, (5056/15625)⟩, ⟨39, true, (2887/8000)⟩, ⟨13, true, (363509/1000000)⟩, ⟨34, true, (200547/500000)⟩, ⟨17, true, (8599/62500)⟩, ⟨69, true, (1399/8000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨346, true, (23631/200000)⟩, ⟨234, true, (314913/1000000)⟩, ⟨15, true, (5056/15625)⟩, ⟨39, true, (2887/8000)⟩, ⟨13, true, (363509/1000000)⟩, ⟨34, true, (200547/500000)⟩, ⟨46, true, (94977/500000)⟩, ⟨468, true, (2081/20000)⟩, ⟨16, true, (177509/1000000)⟩, ⟨568, true, (7763/50000)⟩, ⟨123, true, (170609/500000)⟩, ⟨59, true, (285061/1000000)⟩, ⟨256, true, (38993/250000)⟩, ⟨45, true, (214197/1000000)⟩, ⟨358, true, (110517/1000000)⟩, ⟨38, true, (292043/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 14, 15, 21, 24, 27, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [10, 14, 53, 46, 28], ⟨138, true, (3849/15625)⟩⟩, ⟨.polynomial 39, [6, 41, 14, 48, 26], ⟨48, true, (121663/1000000)⟩⟩, ⟨.polynomial 40, [3, 23, 54, 49, 21], ⟨248, true, (122783/1000000)⟩⟩, ⟨.polynomial 41, [7, 45, 5, 51, 27], ⟨14, true, (55439/200000)⟩⟩, ⟨.polynomial 47, [11, 68, 54, 9, 1, 61, 33], ⟨246, true, (51901/500000)⟩⟩, ⟨.polynomial 14, [42, 8, 4, 16, 19, 60, 29], ⟨89, true, (206713/1000000)⟩⟩, ⟨.polynomial 15, [52, 66, 8, 60, 10, 18, 37], ⟨126, true, (7761/50000)⟩⟩, ⟨.polynomial 42, [65, 28, 21, 3, 22, 49, 26], ⟨58, true, (259567/1000000)⟩⟩]
def state35 : List Endpoint := [⟨58, true, (259567/1000000)⟩, ⟨126, true, (7761/50000)⟩, ⟨89, true, (206713/1000000)⟩, ⟨246, true, (51901/500000)⟩, ⟨14, true, (55439/200000)⟩, ⟨248, true, (122783/1000000)⟩, ⟨48, true, (121663/1000000)⟩, ⟨138, true, (3849/15625)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [72, 17, 66, 58, 70, 52, 36], ⟨68, true, (26511/250000)⟩⟩, ⟨.polynomial 22, [66, 15, 9], ⟨34, true, (401109/1000000)⟩⟩, ⟨.polynomial 24, [67, 1, 54], ⟨38, true, (73011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 11, 17, 68, 67, 31, 52], ⟨567, true, (21187/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 57, 20, 69, 2, 60], ⟨346, true, (118157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [41, 35, 25, 67, 74, 17, 15], ⟨16, true, (177511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [41, 59, 7, 68, 11, 61, 35], ⟨468, true, (104053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [41, 59, 65, 69, 78, 5, 13], ⟨46, true, (47499/250000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (47499/250000)⟩, ⟨468, true, (104053/1000000)⟩, ⟨16, true, (177511/1000000)⟩, ⟨346, true, (118157/1000000)⟩, ⟨567, true, (21187/200000)⟩, ⟨38, true, (73011/250000)⟩, ⟨34, true, (401109/1000000)⟩, ⟨68, true, (26511/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [42, 60, 66, 70, 78, 74, 8], ⟨56, true, (67123/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,9, true⟩, [43, 61, 67, 71, 76, 20, 11], ⟨69, true, (1093/6250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [36, 51, 53, 6, 20, 4, 73], ⟨17, true, (27517/200000)⟩⟩, ⟨.polynomial 32, [76, 3, 6], ⟨34, true, (401153/1000000)⟩⟩, ⟨.polynomial 33, [77, 6, 65], ⟨13, true, (363511/1000000)⟩⟩, ⟨.polynomial 34, [78, 3, 64], ⟨39, true, (4511/12500)⟩⟩, ⟨.polynomial 35, [78, 3, 60], ⟨15, true, (64717/200000)⟩⟩, ⟨.polynomial 36, [77, 18, 10], ⟨234, true, (314959/1000000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (314959/1000000)⟩, ⟨15, true, (64717/200000)⟩, ⟨39, true, (4511/12500)⟩, ⟨13, true, (363511/1000000)⟩, ⟨34, true, (401153/1000000)⟩, ⟨17, true, (27517/200000)⟩, ⟨69, true, (1093/6250)⟩, ⟨56, true, (67123/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨234, true, (314959/1000000)⟩, ⟨15, true, (64717/200000)⟩, ⟨39, true, (4511/12500)⟩, ⟨13, true, (363511/1000000)⟩, ⟨34, true, (401153/1000000)⟩, ⟨17, true, (27517/200000)⟩, ⟨56, true, (67123/250000)⟩, ⟨46, true, (47499/250000)⟩, ⟨468, true, (104053/1000000)⟩, ⟨16, true, (177511/1000000)⟩, ⟨567, true, (21187/200000)⟩, ⟨38, true, (73011/250000)⟩, ⟨68, true, (26511/250000)⟩, ⟨256, true, (38993/250000)⟩, ⟨45, true, (214197/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (7083/50000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 36, 37, 40, 41, 43, 45, 46, 47, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 87, 88] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [10, 29, 27], ⟨569, true, (58387/200000)⟩⟩, ⟨.polynomial 2, [5, 37, 49, 40, 26], ⟨346, true, (29541/250000)⟩⟩, ⟨.polynomial 39, [6, 35, 16, 40, 23], ⟨48, true, (4867/40000)⟩⟩, ⟨.polynomial 40, [3, 21, 46, 41, 20], ⟨248, true, (15349/125000)⟩⟩, ⟨.polynomial 47, [12, 56, 45, 8, 0, 52, 28], ⟨246, true, (103813/1000000)⟩⟩, ⟨.polynomial 49, [18, 7, 4, 57, 47, 53, 31], ⟨269, true, (124797/1000000)⟩⟩, ⟨.polynomial 15, [43, 55, 7, 51, 9, 19, 32], ⟨126, true, (155221/1000000)⟩⟩, ⟨.polynomial 44, [8, 34, 16, 36, 13, 35, 23], ⟨79, true, (12383/125000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (12383/125000)⟩, ⟨126, true, (155221/1000000)⟩, ⟨269, true, (124797/1000000)⟩, ⟨246, true, (103813/1000000)⟩, ⟨248, true, (15349/125000)⟩, ⟨48, true, (4867/40000)⟩, ⟨346, true, (29541/250000)⟩, ⟨569, true, (58387/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 22, [56, 15, 6], ⟨34, true, (10029/25000)⟩⟩, ⟨.polynomial 45, [56, 1, 38], ⟨59, true, (35633/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 29, 23, 55, 60, 13, 11], ⟨16, true, (22189/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [33, 46, 52, 56, 62, 2, 8], ⟨46, true, (95007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [32, 43, 44, 46, 7, 25, 5], ⟨267, true, (120933/1000000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (120933/1000000)⟩, ⟨46, true, (95007/500000)⟩, ⟨16, true, (22189/125000)⟩, ⟨59, true, (35633/125000)⟩, ⟨34, true, (10029/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-73011/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-363511/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-15349/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor6 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-58387/200000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-22189/125000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-124797/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-27517/200000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-120933/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-95007/500000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-26511/250000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-103813/1000000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-35633/125000),[])]
def factor43 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (73011/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((73011/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (363511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((363511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (15349/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((15349/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (58387/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((58387/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (22189/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((22189/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (124797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((124797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (27517/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((27517/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (120933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((120933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (95007/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((95007/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (26511/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((26511/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (103813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((103813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation39.terms (by simpa [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (35633/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((35633/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((73437/500000),(283493/1000000)), ((151599/1000000),(65441/250000)), ((693307/1000000),(346791/500000)), ((380031/500000),(380167/500000)), ((171201/250000),(762331/1000000)), ((171201/250000),(380167/500000)), ((240549/500000),(275061/500000)), ((2983/20000),(227091/1000000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((99989/100000),1), ((114207/250000),(4571/10000)), ((151599/1000000),(428191/1000000)), ((415117/500000),1)]

def box0 : Box := [((31/251),(230881/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((510617/1000000),(220/251)), ((529671/1000000),(220/251)), ((269119/500000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((702049/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(137739/250000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(133733/1000000)⟩, ⟨1,0,false,(230881/500000)⟩, ⟨1,5,true,(269119/500000)⟩, ⟨2,1,false,(48971/125000)⟩, ⟨2,2,true,(76029/125000)⟩, ⟨2,11,true,(370523/1000000)⟩, ⟨3,3,true,(510617/1000000)⟩, ⟨4,2,false,(204049/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(230881/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(838719/1000000)), ((529671/1000000),(5267/6250)), ((269119/500000),(870693/1000000)), ((236479/1000000),(161721/250000)), ((134259/1000000),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(63189/125000)), ((373421/500000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(151977/250000)⟩, ⟨4,10,true,(879949/1000000)⟩, ⟨5,3,false,(838719/1000000)⟩, ⟨6,4,false,(5267/6250)⟩, ⟨7,13,true,(373421/500000)⟩, ⟨8,5,false,(870693/1000000)⟩, ⟨9,7,true,(134259/1000000)⟩, ⟨10,12,false,(63189/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(230881/500000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(838719/1000000)), ((529671/1000000),(5267/6250)), ((269119/500000),(870693/1000000)), ((13737/50000),(583529/1000000)), ((134259/1000000),(100663/200000)), ((203543/1000000),(161721/250000)), ((69323/125000),(870693/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(63189/125000)), ((373421/500000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(237573/1000000)⟩, ⟨12,6,false,(583529/1000000)⟩, ⟨12,7,false,(100663/200000)⟩, ⟨13,6,true,(124151/500000)⟩, ⟨14,9,false,(870693/1000000)⟩, ⟨15,8,true,(184137/1000000)⟩, ⟨16,8,true,(203543/1000000)⟩, ⟨17,6,true,(13737/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(230881/500000)), ((31/251),(342901/1000000)), ((76029/125000),(204049/250000)), ((151977/250000),(838719/1000000)), ((529671/1000000),(5267/6250)), ((269119/500000),(870693/1000000)), ((403149/1000000),(583529/1000000)), ((2983/20000),(80439/250000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(63189/125000)), ((373421/500000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(322709/500000)⟩, ⟨19,8,false,(153073/250000)⟩, ⟨20,7,true,(2983/20000)⟩, ⟨21,7,false,(245857/500000)⟩, ⟨22,7,false,(52767/125000)⟩, ⟨23,1,false,(342901/1000000)⟩, ⟨23,6,true,(403149/1000000)⟩, ⟨23,7,false,(80439/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(230881/500000)), ((31/251),(65441/250000)), ((76029/125000),(762331/1000000)), ((151977/250000),(838719/1000000)), ((529671/1000000),(204049/250000)), ((151977/250000),(870693/1000000)), ((240549/500000),(583529/1000000)), ((2983/20000),(227091/1000000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((879949/1000000),1), ((447419/1000000),(31657/55000)), ((31/251),(63189/125000)), ((373421/500000),1)]
def cutGroup4 : List Cut := [⟨24,1,false,(65441/250000)⟩, ⟨24,6,true,(240549/500000)⟩, ⟨24,7,false,(227091/1000000)⟩, ⟨24,11,true,(447419/1000000)⟩, ⟨25,5,true,(151977/250000)⟩, ⟨26,4,false,(204049/250000)⟩, ⟨27,0,true,(134259/1000000)⟩, ⟨28,2,false,(762331/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134259/1000000),(230881/500000)), ((129137/1000000),(65441/250000)), ((693307/1000000),(762331/1000000)), ((171201/250000),(838719/1000000)), ((529671/1000000),(762331/1000000)), ((151977/250000),(854421/1000000)), ((240549/500000),(275061/500000)), ((2983/20000),(227091/1000000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((879949/1000000),1), ((447419/1000000),(31657/55000)), ((129137/1000000),(467277/1000000)), ((373421/500000),1)]
def cutGroup5 : List Cut := [⟨28,3,true,(171201/250000)⟩, ⟨29,4,false,(762331/1000000)⟩, ⟨30,12,false,(467277/1000000)⟩, ⟨31,5,false,(854421/1000000)⟩, ⟨32,12,true,(129137/1000000)⟩, ⟨33,1,true,(129137/1000000)⟩, ⟨34,2,true,(693307/1000000)⟩, ⟨34,6,false,(275061/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134259/1000000),(386357/1000000)), ((129137/1000000),(65441/250000)), ((693307/1000000),(762331/1000000)), ((171201/250000),(762331/1000000)), ((171201/250000),(762331/1000000)), ((305863/500000),(380167/500000)), ((240549/500000),(275061/500000)), ((2983/20000),(227091/1000000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((879949/1000000),1), ((447419/1000000),(31657/55000)), ((129137/1000000),(462451/1000000)), ((415117/500000),1)]
def cutGroup6 : List Cut := [⟨35,3,false,(762331/1000000)⟩, ⟨35,4,true,(171201/250000)⟩, ⟨36,5,true,(305863/500000)⟩, ⟨37,0,false,(386357/1000000)⟩, ⟨37,13,true,(373951/500000)⟩, ⟨38,5,false,(380167/500000)⟩, ⟨38,12,false,(462451/1000000)⟩, ⟨38,13,true,(415117/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((73437/500000),(283493/1000000)), ((151599/1000000),(65441/250000)), ((693307/1000000),(762331/1000000)), ((171201/250000),(380167/500000)), ((171201/250000),(762331/1000000)), ((171201/250000),(380167/500000)), ((240549/500000),(275061/500000)), ((2983/20000),(227091/1000000)), ((203543/1000000),(153073/250000)), ((322709/500000),(870693/1000000)), ((879949/1000000),1), ((114207/250000),(31657/55000)), ((151599/1000000),(428191/1000000)), ((415117/500000),1)]
def cutGroup7 : List Cut := [⟨39,3,false,(380167/500000)⟩, ⟨39,5,true,(171201/250000)⟩, ⟨40,0,true,(73437/500000)⟩, ⟨41,1,true,(151599/1000000)⟩, ⟨1,0,false,(283493/1000000)⟩, ⟨42,12,false,(428191/1000000)⟩, ⟨43,12,true,(151599/1000000)⟩, ⟨2,11,true,(114207/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨4,2,false,(346791/500000)⟩, ⟨4,3,true,(380031/500000)⟩, ⟨4,10,true,(99989/100000)⟩, ⟨4,11,false,(4571/10000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  exact coordinate_false p hbox hs hstate39


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmpmp
