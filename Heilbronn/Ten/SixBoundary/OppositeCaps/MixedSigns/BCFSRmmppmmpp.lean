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

/-! The scalar contradiction of the BC/FS route Rmmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52647048763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52647048763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5194437501237/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5194437501237/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10353951237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10353951237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [[(-1,[256, 279]), (1,[257, 269]), (-1,[259, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(-1,[257, 178]), (1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (-1,[269, 579]), (1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 2 5 6 9
def clause : Clause := [[(-1,[256, 19]), (-1,[569, 12]), (-1,[269, 15]), (1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 2 5 7 9
def clause : Clause := [[(-1,[257, 19]), (-1,[579, 12]), (-1,[279, 15]), (1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(-1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [[(-1,[245, 168]), (-1,[145, 268]), (-1,[125, 468]), (1,[124, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 7 3 1 6 8
def clause : Clause := [[(-1,[136, 278]), (1,[168, 237]), (-1,[368, 127]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,0,5,6,7⟩
def clause : Clause := [[(-1,[25, 267]), (1,[26, 257]), (-1,[27, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,5,6,7,8⟩
def clause : Clause := [[(-1,[256, 278]), (1,[257, 268]), (-1,[258, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(1,[125, 578]), (-1,[257, 158]), (-1,[258, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (5,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (1,[125, 79]), (-1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 50, 30], ⟨127, false, (92731/200000)⟩⟩, ⟨.polynomial 1, [8, 52, 44], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [9, 43, 28], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [73, 49, 72, 52, 11], ⟨29, true, (21657/200000)⟩⟩, ⟨.polynomial 4, [56, 49, 55, 52, 1], ⟨126, true, (129087/1000000)⟩⟩, ⟨.polynomial 5, [56, 46, 54, 50, 2], ⟨269, true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [64, 44, 62, 45, 8], ⟨234, true, (1207/12500)⟩⟩, ⟨.polynomial 6, [65, 45, 63, 46, 20], ⟨138, true, (100951/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (100951/1000000)⟩, ⟨234, true, (1207/12500)⟩, ⟨269, true, (129087/1000000)⟩, ⟨126, true, (129087/1000000)⟩, ⟨29, true, (21657/200000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨127, false, (92731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [47, 41, 46, 42, 13], ⟨148, true, (7083/50000)⟩⟩, ⟨.polynomial 8, [59, 37, 58, 39, 17], ⟨579, true, (21657/200000)⟩⟩, ⟨.polynomial 9, [64, 40, 62, 42, 11], ⟨127, true, (192787/1000000)⟩⟩, ⟨.polynomial 10, [50, 42, 46, 45, 14], ⟨146, true, (168839/1000000)⟩⟩, ⟨.polynomial 11, [51, 42, 49, 44, 13], ⟨137, true, (39967/250000)⟩⟩, ⟨.polynomial 12, [66, 43, 63, 45, 12], ⟨457, true, (111923/1000000)⟩⟩, ⟨.polynomial 13, [64, 38, 56, 44, 13], ⟨578, true, (111923/1000000)⟩⟩, ⟨.polynomial 14, [11, 43, 75, 64, 30], ⟨129, true, (113051/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (113051/1000000)⟩, ⟨578, true, (111923/1000000)⟩, ⟨457, true, (111923/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨146, true, (168839/1000000)⟩, ⟨127, true, (192787/1000000)⟩, ⟨579, true, (21657/200000)⟩, ⟨148, true, (7083/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 38, 10, 6, 14], ⟨279, true, (69243/500000)⟩⟩, ⟨.polynomial 16, [68, 77, 44, 86, 11, 79, 24], ⟨16, true, (46887/500000)⟩⟩, ⟨.polynomial 17, [68, 78, 8, 87, 1, 80, 25], ⟨17, true, (19829/200000)⟩⟩, ⟨.polynomial 18, [74, 1, 53, 87, 71, 83, 29], ⟨56, true, (60411/500000)⟩⟩, ⟨.polynomial 19, [59, 79, 8, 85, 55, 83, 34], ⟨346, true, (13667/125000)⟩⟩, ⟨.polynomial 20, [61, 16, 55, 78, 60, 72, 24], ⟨246, true, (23551/250000)⟩⟩, ⟨.polynomial 21, [74, 60, 51, 15, 69, 62, 26], ⟨258, true, (71843/500000)⟩⟩, ⟨.polynomial 22, [87, 15, 82, 62, 86, 58, 41], ⟨468, true, (14397/125000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (14397/125000)⟩, ⟨258, true, (71843/500000)⟩, ⟨246, true, (23551/250000)⟩, ⟨346, true, (13667/125000)⟩, ⟨56, true, (60411/500000)⟩, ⟨17, true, (19829/200000)⟩, ⟨16, true, (46887/500000)⟩, ⟨279, true, (69243/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [2, 11, 69, 63, 77, 59, 35], ⟨467, true, (12377/100000)⟩⟩, ⟨.polynomial 24, [76, 12, 70, 62, 75, 60, 36], ⟨567, true, (68239/500000)⟩⟩, ⟨.polynomial 25, [78, 48, 54, 71, 10, 0, 33], ⟨167, true, (117691/1000000)⟩⟩, ⟨.polynomial 26, [82, 52, 61, 71, 79, 3, 37], ⟨568, true, (34559/250000)⟩⟩, ⟨.polynomial 27, [96, 92, 6], ⟨24, true, (70051/250000)⟩⟩, ⟨.polynomial 28, [97, 9, 80], ⟨25, true, (153411/500000)⟩⟩, ⟨.polynomial 29, [96, 94, 9], ⟨34, true, (36917/125000)⟩⟩, ⟨.polynomial 30, [95, 90, 7], ⟨48, true, (37647/125000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (37647/125000)⟩, ⟨34, true, (36917/125000)⟩, ⟨25, true, (153411/500000)⟩, ⟨24, true, (70051/250000)⟩, ⟨568, true, (34559/250000)⟩, ⟨167, true, (117691/1000000)⟩, ⟨567, true, (68239/500000)⟩, ⟨467, true, (12377/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [93, 13, 62], ⟨15, true, (57029/200000)⟩⟩, ⟨.polynomial 32, [13, 92, 5], ⟨58, true, (176029/500000)⟩⟩, ⟨.polynomial 33, [91, 29, 69], ⟨123, true, (315087/1000000)⟩⟩, ⟨.polynomial 34, [13, 80, 10], ⟨247, true, (155487/500000)⟩⟩, ⟨.polynomial 35, [87, 81, 10], ⟨257, true, (161239/500000)⟩⟩, ⟨.polynomial 36, [44, 20, 27], ⟨257, false, (253109/500000)⟩⟩, ⟨.polynomial 37, [24, 70, 68], ⟨145, true, (297923/1000000)⟩⟩, ⟨.polynomial 38, [69, 13, 12], ⟨156, true, (347169/1000000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (347169/1000000)⟩, ⟨145, true, (297923/1000000)⟩, ⟨257, false, (253109/500000)⟩, ⟨257, true, (161239/500000)⟩, ⟨247, true, (155487/500000)⟩, ⟨123, true, (315087/1000000)⟩, ⟨58, true, (176029/500000)⟩, ⟨15, true, (57029/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (347169/1000000)⟩, ⟨145, true, (297923/1000000)⟩, ⟨257, false, (253109/500000)⟩, ⟨257, true, (161239/500000)⟩, ⟨247, true, (155487/500000)⟩, ⟨123, true, (315087/1000000)⟩, ⟨58, true, (176029/500000)⟩, ⟨15, true, (57029/200000)⟩, ⟨48, true, (37647/125000)⟩, ⟨34, true, (36917/125000)⟩, ⟨25, true, (153411/500000)⟩, ⟨24, true, (70051/250000)⟩, ⟨567, true, (68239/500000)⟩, ⟨258, true, (71843/500000)⟩, ⟨246, true, (23551/250000)⟩, ⟨56, true, (60411/500000)⟩, ⟨17, true, (19829/200000)⟩, ⟨16, true, (46887/500000)⟩, ⟨279, true, (69243/500000)⟩, ⟨129, true, (113051/1000000)⟩, ⟨578, true, (111923/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨127, true, (192787/1000000)⟩, ⟨579, true, (21657/200000)⟩, ⟨148, true, (7083/50000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨234, true, (1207/12500)⟩, ⟨126, true, (129087/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 35, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 85, 89, 91, 92, 95, 96, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [53, 20, 50], ⟨158, true, (297923/1000000)⟩⟩, ⟨.polynomial 40, [13, 24, 49], ⟨569, true, (337763/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (702077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 59, 20, 78, 11, 62, 27], ⟨468, true, (129191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 60, 21, 79, 10, 61, 3], ⟨568, true, (7919/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 58, 21, 77, 14, 66, 65], ⟨347, true, (11997/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [48, 59, 22, 78, 80, 63, 31], ⟨378, true, (2353/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 58, 77, 24, 86, 12, 76], ⟨236, true, (120429/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (120429/1000000)⟩, ⟨378, true, (2353/25000)⟩, ⟨347, true, (11997/62500)⟩, ⟨568, true, (7919/50000)⟩, ⟨468, true, (129191/1000000)⟩, ⟨134, false, (702077/1000000)⟩, ⟨569, true, (337763/1000000)⟩, ⟨158, true, (297923/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [45, 64, 35, 0, 76, 69, 9], ⟨456, true, (80543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [46, 65, 36, 1, 13, 3, 63], ⟨467, true, (35767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 66, 37, 2, 72, 3, 60], ⟨678, true, (29857/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [45, 11, 38, 77, 37, 72, 71], ⟨346, true, (4333/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [46, 12, 39, 78, 81, 69, 37], ⟨368, true, (23471/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [47, 66, 35, 16, 51, 50], ⟨237, false, (6333/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [48, 67, 36, 17, 48], ⟨127, false, (420177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 68, 37, 18, 41, 76, 75], ⟨347, true, (234313/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (234313/1000000)⟩, ⟨127, false, (420177/1000000)⟩, ⟨237, false, (6333/10000)⟩, ⟨368, true, (23471/250000)⟩, ⟨346, true, (4333/31250)⟩, ⟨678, true, (29857/250000)⟩, ⟨467, true, (35767/250000)⟩, ⟨456, true, (80543/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [50, 69, 38, 19, 85, 73, 41], ⟨378, true, (24017/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [51, 70, 39, 20, 85, 18], ⟨457, true, (66629/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [52, 71, 40, 21, 31, 17], ⟨578, true, (65479/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [53, 72, 41, 22, 84, 71], ⟨579, true, (113123/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 32, 84, 86, 87, 42], ⟨126, true, (40729/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [23, 33, 85, 87, 86, 39], ⟨269, true, (7647/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,1, true⟩, [55, 20, 0, 88, 100, 29, 93], ⟨16, true, (66013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [56, 21, 1, 89, 56], ⟨569, false, (507049/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, false, (507049/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨269, true, (7647/50000)⟩, ⟨126, true, (40729/250000)⟩, ⟨579, true, (113123/1000000)⟩, ⟨578, true, (65479/500000)⟩, ⟨457, true, (66629/500000)⟩, ⟨378, true, (24017/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 77, 78, 6, 35, 34, 102], ⟨27, true, (159293/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 78, 79, 7, 98, 40, 2], ⟨67, true, (106843/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 74, 6, 38, 33, 3, 97], ⟨17, true, (34237/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 75, 7, 39, 94, 6, 46], ⟨127, true, (23073/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 76, 8, 40, 93, 6], ⟨279, true, (16141/100000)⟩⟩, ⟨.polynomial 42, [102, 99, 25], ⟨48, true, (315191/1000000)⟩⟩, ⟨.polynomial 43, [102, 3, 83], ⟨15, true, (80737/250000)⟩⟩, ⟨.polynomial 44, [46, 101, 26], ⟨58, true, (186101/500000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (186101/500000)⟩, ⟨15, true, (80737/250000)⟩, ⟨48, true, (315191/1000000)⟩, ⟨279, true, (16141/100000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩, ⟨67, true, (106843/1000000)⟩, ⟨27, true, (159293/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [6, 102, 21], ⟨78, true, (319271/1000000)⟩⟩, ⟨.polynomial 46, [25, 12, 89], ⟨123, true, (75269/200000)⟩⟩, ⟨.polynomial 47, [48, 98, 24], ⟨247, true, (10321/31250)⟩⟩, ⟨.polynomial 2, [68, 6, 15], ⟨257, false, (59807/125000)⟩⟩, ⟨.polynomial 48, [15, 99, 87], ⟨128, true, (87229/250000)⟩⟩, ⟨.polynomial 49, [101, 100, 26], ⟨278, true, (76357/250000)⟩⟩, ⟨.polynomial 50, [20, 92, 91], ⟨145, true, (159629/500000)⟩⟩, ⟨.polynomial 51, [92, 20, 89], ⟨158, true, (158479/500000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (158479/500000)⟩, ⟨145, true, (159629/500000)⟩, ⟨278, true, (76357/250000)⟩, ⟨128, true, (87229/250000)⟩, ⟨257, false, (59807/125000)⟩, ⟨247, true, (10321/31250)⟩, ⟨123, true, (75269/200000)⟩, ⟨78, true, (319271/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨158, true, (158479/500000)⟩, ⟨145, true, (159629/500000)⟩, ⟨278, true, (76357/250000)⟩, ⟨128, true, (87229/250000)⟩, ⟨257, false, (59807/125000)⟩, ⟨247, true, (10321/31250)⟩, ⟨123, true, (75269/200000)⟩, ⟨78, true, (319271/1000000)⟩, ⟨58, true, (186101/500000)⟩, ⟨15, true, (80737/250000)⟩, ⟨48, true, (315191/1000000)⟩, ⟨279, true, (16141/100000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩, ⟨27, true, (159293/1000000)⟩, ⟨569, false, (507049/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨579, true, (113123/1000000)⟩, ⟨378, true, (24017/250000)⟩, ⟨347, true, (234313/1000000)⟩, ⟨127, false, (420177/1000000)⟩, ⟨237, false, (6333/10000)⟩, ⟨368, true, (23471/250000)⟩, ⟨346, true, (4333/31250)⟩, ⟨467, true, (35767/250000)⟩, ⟨456, true, (80543/500000)⟩, ⟨236, true, (120429/1000000)⟩, ⟨568, true, (7919/50000)⟩, ⟨134, false, (702077/1000000)⟩, ⟨156, true, (347169/1000000)⟩, ⟨257, true, (161239/500000)⟩, ⟨25, true, (153411/500000)⟩, ⟨129, true, (113051/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 37, 40, 43, 50, 59, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [31, 32, 79, 67, 40], ⟨29, true, (118743/1000000)⟩⟩, ⟨.polynomial 4, [70, 67, 69, 13, 5], ⟨126, true, (5617/31250)⟩⟩, ⟨.polynomial 5, [70, 13, 69, 68, 6], ⟨269, true, (16627/100000)⟩⟩, ⟨.polynomial 6, [9, 66, 74, 67, 39], ⟨234, true, (109681/1000000)⟩⟩, ⟨.polynomial 6, [10, 67, 75, 68, 49], ⟨138, true, (28667/250000)⟩⟩, ⟨.polynomial 52, [82, 6, 14, 70, 42], ⟨45, true, (47687/200000)⟩⟩, ⟨.polynomial 10, [70, 35, 66, 7, 43], ⟨146, true, (20713/100000)⟩⟩, ⟨.polynomial 12, [12, 64, 37, 65, 27], ⟨457, true, (36119/250000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (36119/250000)⟩, ⟨146, true, (20713/100000)⟩, ⟨45, true, (47687/200000)⟩, ⟨138, true, (28667/250000)⟩, ⟨234, true, (109681/1000000)⟩, ⟨269, true, (16627/100000)⟩, ⟨126, true, (5617/31250)⟩, ⟨29, true, (118743/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [38, 63, 10, 65, 28], ⟨578, true, (138977/1000000)⟩⟩, ⟨.polynomial 14, [8, 65, 82, 76, 56], ⟨129, true, (28631/250000)⟩⟩, ⟨.polynomial 15, [77, 63, 7, 27, 25], ⟨279, true, (5137/31250)⟩⟩, ⟨.polynomial 20, [76, 9, 12, 37, 75, 79, 48], ⟨246, true, (23121/200000)⟩⟩, ⟨.polynomial 53, [72, 14, 34, 24, 7, 78, 33], ⟨168, true, (19179/200000)⟩⟩, ⟨.polynomial 54, [7, 10, 38, 12, 88, 80, 54], ⟨56, true, (14069/100000)⟩⟩, ⟨.polynomial 21, [83, 77, 14, 10, 17, 79, 42], ⟨258, true, (101413/500000)⟩⟩, ⟨.polynomial 24, [83, 48, 81, 77, 45, 75, 58], ⟨567, true, (35651/250000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (35651/250000)⟩, ⟨258, true, (101413/500000)⟩, ⟨56, true, (14069/100000)⟩, ⟨168, true, (19179/200000)⟩, ⟨246, true, (23121/200000)⟩, ⟨279, true, (5137/31250)⟩, ⟨129, true, (28631/250000)⟩, ⟨578, true, (138977/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 55, [86, 76, 17, 42, 85, 39, 58], ⟨356, true, (171089/1000000)⟩⟩, ⟨.polynomial 56, [76, 30, 25, 75, 27, 74, 65], ⟨178, true, (55553/500000)⟩⟩, ⟨.polynomial 27, [96, 93, 6], ⟨24, true, (60321/200000)⟩⟩, ⟨.polynomial 28, [97, 5, 87], ⟨25, true, (32669/100000)⟩⟩, ⟨.polynomial 32, [6, 92, 47], ⟨58, true, (39207/100000)⟩⟩, ⟨.polynomial 33, [47, 19, 81], ⟨123, true, (393173/1000000)⟩⟩, ⟨.polynomial 34, [10, 88, 46], ⟨247, true, (351673/1000000)⟩⟩, ⟨.polynomial 35, [91, 89, 7], ⟨257, true, (82151/250000)⟩⟩]
def state12 : List Endpoint := [⟨257, true, (82151/250000)⟩, ⟨247, true, (351673/1000000)⟩, ⟨123, true, (393173/1000000)⟩, ⟨58, true, (39207/100000)⟩, ⟨25, true, (32669/100000)⟩, ⟨24, true, (60321/200000)⟩, ⟨178, true, (55553/500000)⟩, ⟨356, true, (171089/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [63, 13, 41], ⟨257, false, (237741/500000)⟩⟩, ⟨.polynomial 37, [17, 83, 82], ⟨145, true, (82619/250000)⟩⟩, ⟨.polynomial 39, [83, 17, 8], ⟨158, true, (343083/1000000)⟩⟩, ⟨.polynomial 40, [11, 44, 80], ⟨569, true, (348727/1000000)⟩⟩, ⟨.polynomial 41, [2], ⟨134, false, (167381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [81, 17, 104, 107, 38, 98, 3], ⟨156, true, (186987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 13, 16, 106, 40, 93, 89], ⟨468, true, (136371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 91, 47, 107, 10, 92, 4], ⟨568, true, (170381/1000000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (170381/1000000)⟩, ⟨468, true, (136371/1000000)⟩, ⟨156, true, (186987/500000)⟩, ⟨134, false, (167381/250000)⟩, ⟨569, true, (348727/1000000)⟩, ⟨158, true, (343083/1000000)⟩, ⟨145, true, (82619/250000)⟩, ⟨257, false, (237741/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨568, true, (170381/1000000)⟩, ⟨468, true, (136371/1000000)⟩, ⟨156, true, (186987/500000)⟩, ⟨134, false, (167381/250000)⟩, ⟨569, true, (348727/1000000)⟩, ⟨158, true, (343083/1000000)⟩, ⟨145, true, (82619/250000)⟩, ⟨257, false, (237741/500000)⟩, ⟨257, true, (82151/250000)⟩, ⟨247, true, (351673/1000000)⟩, ⟨123, true, (393173/1000000)⟩, ⟨25, true, (32669/100000)⟩, ⟨24, true, (60321/200000)⟩, ⟨178, true, (55553/500000)⟩, ⟨567, true, (35651/250000)⟩, ⟨258, true, (101413/500000)⟩, ⟨56, true, (14069/100000)⟩, ⟨168, true, (19179/200000)⟩, ⟨246, true, (23121/200000)⟩, ⟨279, true, (5137/31250)⟩, ⟨129, true, (28631/250000)⟩, ⟨146, true, (20713/100000)⟩, ⟨138, true, (28667/250000)⟩, ⟨234, true, (109681/1000000)⟩, ⟨126, true, (5617/31250)⟩, ⟨278, true, (76357/250000)⟩, ⟨78, true, (319271/1000000)⟩, ⟨15, true, (80737/250000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩, ⟨27, true, (159293/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨378, true, (24017/250000)⟩, ⟨347, true, (234313/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 30, 34, 39, 41, 44, 45, 46, 48, 50, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 59, 31, 75, 26, 32, 13], ⟨678, true, (64819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 18, 72, 32, 79, 11, 71], ⟨236, true, (130073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [45, 61, 26, 0, 11, 35, 59], ⟨467, true, (33587/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 24, 27, 21, 73, 65, 25], ⟨368, true, (95857/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [44, 6, 28, 71, 27, 68, 67], ⟨346, true, (18641/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [45, 61, 33, 13, 49, 48], ⟨237, false, (632619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [46, 62, 34, 14, 46], ⟨127, false, (414051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 63, 35, 15, 30, 71, 70], ⟨347, true, (242373/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (242373/1000000)⟩, ⟨127, false, (414051/1000000)⟩, ⟨237, false, (632619/1000000)⟩, ⟨346, true, (18641/125000)⟩, ⟨368, true, (95857/1000000)⟩, ⟨467, true, (33587/200000)⟩, ⟨236, true, (130073/1000000)⟩, ⟨678, true, (64819/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [48, 64, 36, 16, 78, 68, 30], ⟨378, true, (1269/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [49, 65, 37, 17, 78, 15], ⟨457, true, (148243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [50, 66, 38, 18, 25, 15], ⟨578, true, (78741/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [51, 67, 39, 19, 77, 66], ⟨579, true, (22761/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 26, 77, 79, 23, 42], ⟨26, true, (95053/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [20, 27, 78, 80, 90, 40, 42], ⟨16, true, (146571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [21, 28, 79, 81, 82, 42], ⟨126, true, (45217/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [22, 29, 80, 82, 30, 40], ⟨268, true, (99409/1000000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (99409/1000000)⟩, ⟨126, true, (45217/250000)⟩, ⟨16, true, (146571/1000000)⟩, ⟨26, true, (95053/1000000)⟩, ⟨579, true, (22761/200000)⟩, ⟨578, true, (78741/500000)⟩, ⟨457, true, (148243/1000000)⟩, ⟨378, true, (1269/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [23, 30, 81, 83, 82, 35], ⟨269, true, (41973/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [56, 21, 0, 84, 56], ⟨569, false, (492097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 74, 75, 8, 30, 29, 95], ⟨27, true, (33223/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 75, 76, 9, 93, 35, 5], ⟨67, true, (114999/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 73, 8, 34, 47, 6, 92], ⟨17, true, (74423/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 74, 9, 35, 89, 6, 41], ⟨127, true, (11969/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 75, 10, 36, 88, 5], ⟨279, true, (2656/15625)⟩⟩, ⟨.polynomial 57, [10, 39, 90], ⟨25, true, (328743/1000000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (328743/1000000)⟩, ⟨279, true, (2656/15625)⟩, ⟨127, true, (11969/50000)⟩, ⟨17, true, (74423/500000)⟩, ⟨67, true, (114999/1000000)⟩, ⟨27, true, (33223/200000)⟩, ⟨569, false, (492097/1000000)⟩, ⟨269, true, (41973/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 58, [99, 10, 83], ⟨13, true, (332571/1000000)⟩⟩, ⟨.polynomial 42, [99, 96, 26], ⟨48, true, (322371/1000000)⟩⟩, ⟨.polynomial 43, [99, 5, 82], ⟨15, true, (167423/500000)⟩⟩, ⟨.polynomial 44, [43, 98, 27], ⟨58, true, (404071/1000000)⟩⟩, ⟨.polynomial 45, [8, 99, 27], ⟨78, true, (337637/1000000)⟩⟩, ⟨.polynomial 46, [27, 14, 88], ⟨123, true, (403941/1000000)⟩⟩, ⟨.polynomial 47, [48, 95, 27], ⟨247, true, (18827/50000)⟩⟩, ⟨.polynomial 2, [70, 8, 19], ⟨257, false, (1173/2500)⟩⟩]
def state17 : List Endpoint := [⟨257, false, (1173/2500)⟩, ⟨247, true, (18827/50000)⟩, ⟨123, true, (403941/1000000)⟩, ⟨78, true, (337637/1000000)⟩, ⟨58, true, (404071/1000000)⟩, ⟨15, true, (167423/500000)⟩, ⟨48, true, (322371/1000000)⟩, ⟨13, true, (332571/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [17, 16, 49], ⟨128, true, (94043/250000)⟩⟩, ⟨.polynomial 49, [98, 17, 32], ⟨278, true, (322047/1000000)⟩⟩, ⟨.polynomial 50, [24, 91, 90], ⟨145, true, (334243/1000000)⟩⟩, ⟨.polynomial 51, [91, 24, 48], ⟨158, true, (90397/250000)⟩⟩, ⟨.polynomial 3, [12, 56, 113, 102, 76], ⟨29, true, (7643/62500)⟩⟩, ⟨.polynomial 59, [13, 102, 18, 104, 5], ⟨26, true, (19617/200000)⟩⟩, ⟨.polynomial 4, [106, 103, 105, 16, 6], ⟨126, true, (46251/250000)⟩⟩, ⟨.polynomial 60, [106, 5, 54, 104, 7], ⟨268, true, (52017/500000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (52017/500000)⟩, ⟨126, true, (46251/250000)⟩, ⟨26, true, (19617/200000)⟩, ⟨29, true, (7643/62500)⟩, ⟨158, true, (90397/250000)⟩, ⟨145, true, (334243/1000000)⟩, ⟨278, true, (322047/1000000)⟩, ⟨128, true, (94043/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨268, true, (52017/500000)⟩, ⟨126, true, (46251/250000)⟩, ⟨26, true, (19617/200000)⟩, ⟨29, true, (7643/62500)⟩, ⟨158, true, (90397/250000)⟩, ⟨145, true, (334243/1000000)⟩, ⟨278, true, (322047/1000000)⟩, ⟨128, true, (94043/250000)⟩, ⟨257, false, (1173/2500)⟩, ⟨247, true, (18827/50000)⟩, ⟨123, true, (403941/1000000)⟩, ⟨78, true, (337637/1000000)⟩, ⟨58, true, (404071/1000000)⟩, ⟨15, true, (167423/500000)⟩, ⟨48, true, (322371/1000000)⟩, ⟨13, true, (332571/1000000)⟩, ⟨279, true, (2656/15625)⟩, ⟨127, true, (11969/50000)⟩, ⟨17, true, (74423/500000)⟩, ⟨27, true, (33223/200000)⟩, ⟨569, false, (492097/1000000)⟩, ⟨16, true, (146571/1000000)⟩, ⟨579, true, (22761/200000)⟩, ⟨378, true, (1269/12500)⟩, ⟨347, true, (242373/1000000)⟩, ⟨127, false, (414051/1000000)⟩, ⟨237, false, (632619/1000000)⟩, ⟨346, true, (18641/125000)⟩, ⟨368, true, (95857/1000000)⟩, ⟨467, true, (33587/200000)⟩, ⟨236, true, (130073/1000000)⟩, ⟨678, true, (64819/500000)⟩, ⟨468, true, (136371/1000000)⟩, ⟨156, true, (186987/500000)⟩, ⟨134, false, (167381/250000)⟩, ⟨257, true, (82151/250000)⟩, ⟨258, true, (101413/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 26, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 48, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [69, 16, 68, 67, 8], ⟨269, true, (137/800)⟩⟩, ⟨.polynomial 6, [11, 65, 73, 66, 40], ⟨234, true, (567/5000)⟩⟩, ⟨.polynomial 6, [12, 66, 74, 67, 50], ⟨138, true, (29639/250000)⟩⟩, ⟨.polynomial 61, [69, 0, 67, 66, 37], ⟨358, true, (95443/1000000)⟩⟩, ⟨.polynomial 62, [39, 8, 40, 63, 47], ⟨578, true, (164759/1000000)⟩⟩, ⟨.polynomial 63, [20, 10, 18, 70, 45], ⟨14, true, (293929/1000000)⟩⟩, ⟨.polynomial 64, [16, 66, 23, 71, 51], ⟨137, true, (162323/1000000)⟩⟩, ⟨.polynomial 10, [72, 40, 69, 12, 47], ⟨146, true, (222097/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (222097/1000000)⟩, ⟨137, true, (162323/1000000)⟩, ⟨14, true, (293929/1000000)⟩, ⟨578, true, (164759/1000000)⟩, ⟨358, true, (95443/1000000)⟩, ⟨138, true, (29639/250000)⟩, ⟨234, true, (567/5000)⟩, ⟨269, true, (137/800)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [17, 67, 43, 68, 33], ⟨457, true, (79191/500000)⟩⟩, ⟨.polynomial 14, [12, 67, 83, 77, 59], ⟨129, true, (7189/62500)⟩⟩, ⟨.polynomial 15, [78, 66, 9, 32, 30], ⟨279, true, (170761/1000000)⟩⟩, ⟨.polynomial 65, [77, 32, 16, 88, 74, 87, 45], ⟨56, true, (147039/1000000)⟩⟩, ⟨.polynomial 20, [78, 13, 17, 42, 77, 81, 52], ⟨246, true, (61041/500000)⟩⟩, ⟨.polynomial 53, [75, 19, 41, 30, 10, 80, 39], ⟨168, true, (101043/1000000)⟩⟩, ⟨.polynomial 21, [84, 78, 18, 12, 21, 80, 48], ⟨258, true, (45407/200000)⟩⟩, ⟨.polynomial 24, [84, 8, 82, 78, 50, 77, 61], ⟨567, true, (143813/1000000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (143813/1000000)⟩, ⟨258, true, (45407/200000)⟩, ⟨168, true, (101043/1000000)⟩, ⟨246, true, (61041/500000)⟩, ⟨56, true, (147039/1000000)⟩, ⟨279, true, (170761/1000000)⟩, ⟨129, true, (7189/62500)⟩, ⟨457, true, (79191/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [87, 78, 21, 46, 86, 43, 61], ⟨356, true, (92559/500000)⟩⟩, ⟨.polynomial 56, [78, 35, 29, 77, 31, 76, 68], ⟨178, true, (117973/1000000)⟩⟩, ⟨.polynomial 66, [84, 4, 23, 46, 81, 50, 52], ⟨568, true, (87189/500000)⟩⟩, ⟨.polynomial 27, [21, 95, 6], ⟨24, true, (313167/1000000)⟩⟩, ⟨.polynomial 28, [22, 8, 89], ⟨25, true, (84531/250000)⟩⟩, ⟨.polynomial 32, [9, 94, 2], ⟨58, true, (414417/1000000)⟩⟩, ⟨.polynomial 33, [52, 23, 84], ⟨123, true, (408077/1000000)⟩⟩, ⟨.polynomial 34, [10, 90, 52], ⟨247, true, (383017/1000000)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (383017/1000000)⟩, ⟨123, true, (408077/1000000)⟩, ⟨58, true, (414417/1000000)⟩, ⟨25, true, (84531/250000)⟩, ⟨24, true, (313167/1000000)⟩, ⟨568, true, (87189/500000)⟩, ⟨178, true, (117973/1000000)⟩, ⟨356, true, (92559/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [93, 91, 8], ⟨257, true, (329813/1000000)⟩⟩, ⟨.polynomial 36, [67, 14, 47], ⟨257, false, (468423/1000000)⟩⟩, ⟨.polynomial 67, [93, 26, 57], ⟨278, true, (20417/62500)⟩⟩, ⟨.polynomial 37, [18, 87, 86], ⟨145, true, (172191/500000)⟩⟩, ⟨.polynomial 39, [87, 23, 10], ⟨158, true, (93933/250000)⟩⟩, ⟨.polynomial 40, [13, 51, 85], ⟨569, true, (175309/500000)⟩⟩, ⟨.polynomial 41, [2], ⟨134, false, (327809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [86, 18, 107, 33, 44, 101, 3], ⟨156, true, (384609/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (384609/1000000)⟩, ⟨134, false, (327809/500000)⟩, ⟨569, true, (175309/500000)⟩, ⟨158, true, (93933/250000)⟩, ⟨145, true, (172191/500000)⟩, ⟨278, true, (20417/62500)⟩, ⟨257, false, (468423/1000000)⟩, ⟨257, true, (329813/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨156, true, (384609/1000000)⟩, ⟨134, false, (327809/500000)⟩, ⟨569, true, (175309/500000)⟩, ⟨158, true, (93933/250000)⟩, ⟨145, true, (172191/500000)⟩, ⟨278, true, (20417/62500)⟩, ⟨257, false, (468423/1000000)⟩, ⟨257, true, (329813/1000000)⟩, ⟨247, true, (383017/1000000)⟩, ⟨123, true, (408077/1000000)⟩, ⟨58, true, (414417/1000000)⟩, ⟨25, true, (84531/250000)⟩, ⟨24, true, (313167/1000000)⟩, ⟨178, true, (117973/1000000)⟩, ⟨356, true, (92559/500000)⟩, ⟨567, true, (143813/1000000)⟩, ⟨258, true, (45407/200000)⟩, ⟨168, true, (101043/1000000)⟩, ⟨246, true, (61041/500000)⟩, ⟨56, true, (147039/1000000)⟩, ⟨279, true, (170761/1000000)⟩, ⟨129, true, (7189/62500)⟩, ⟨457, true, (79191/500000)⟩, ⟨146, true, (222097/1000000)⟩, ⟨14, true, (293929/1000000)⟩, ⟨358, true, (95443/1000000)⟩, ⟨138, true, (29639/250000)⟩, ⟨234, true, (567/5000)⟩, ⟨126, true, (46251/250000)⟩, ⟨78, true, (337637/1000000)⟩, ⟨15, true, (167423/500000)⟩, ⟨48, true, (322371/1000000)⟩, ⟨127, true, (11969/50000)⟩, ⟨17, true, (74423/500000)⟩, ⟨27, true, (33223/200000)⟩, ⟨16, true, (146571/1000000)⟩, ⟨378, true, (1269/12500)⟩, ⟨347, true, (242373/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 33, 43, 45, 46, 49, 50, 51, 53, 55, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 14, 19, 77, 31, 65, 62], ⟨468, true, (141443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [54, 64, 36, 78, 11, 26, 4], ⟨568, true, (35977/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 65, 37, 79, 31, 38, 15], ⟨678, true, (137109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 20, 76, 38, 83, 12, 75], ⟨236, true, (65957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [51, 67, 32, 0, 12, 41, 65], ⟨467, true, (175737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 28, 33, 23, 77, 70, 31], ⟨368, true, (96559/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 6, 34, 76, 33, 73, 72], ⟨346, true, (151697/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [51, 67, 39, 14, 55, 54], ⟨237, false, (158121/250000)⟩⟩]
def state23 : List Endpoint := [⟨237, false, (158121/250000)⟩, ⟨346, true, (151697/1000000)⟩, ⟨368, true, (96559/1000000)⟩, ⟨467, true, (175737/1000000)⟩, ⟨236, true, (65957/500000)⟩, ⟨678, true, (137109/1000000)⟩, ⟨568, true, (35977/200000)⟩, ⟨468, true, (141443/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [52, 68, 40, 15, 52], ⟨127, false, (206421/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 69, 41, 16, 36, 76, 75], ⟨347, true, (244177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [54, 70, 42, 17, 82, 35, 36], ⟨378, true, (51893/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [55, 71, 43, 18, 27, 14], ⟨578, true, (173559/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [56, 72, 44, 19, 81, 71], ⟨579, true, (5697/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 28, 81, 83, 24, 47], ⟨26, true, (10011/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [20, 29, 82, 84, 93, 44, 47], ⟨16, true, (152103/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [21, 30, 83, 85, 86, 47], ⟨126, true, (185311/1000000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (185311/1000000)⟩, ⟨16, true, (152103/1000000)⟩, ⟨26, true, (10011/100000)⟩, ⟨579, true, (5697/50000)⟩, ⟨578, true, (173559/1000000)⟩, ⟨378, true, (51893/500000)⟩, ⟨347, true, (244177/1000000)⟩, ⟨127, false, (206421/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [22, 31, 84, 86, 32, 21], ⟨268, true, (27483/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [23, 32, 85, 87, 86, 37], ⟨269, true, (21461/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [24, 33, 86, 88, 60, 21, 31], ⟨168, false, (12751/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [62, 21, 1, 89, 63, 78], ⟨156, false, (265211/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [63, 22, 2, 90, 63], ⟨569, false, (488301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 81, 82, 43, 33, 32, 100], ⟨27, true, (42479/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 79, 9, 37, 52, 7, 96], ⟨17, true, (38213/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 80, 10, 38, 94, 7, 44], ⟨127, true, (120847/500000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (120847/500000)⟩, ⟨17, true, (38213/250000)⟩, ⟨27, true, (42479/250000)⟩, ⟨569, false, (488301/1000000)⟩, ⟨156, false, (265211/500000)⟩, ⟨168, false, (12751/31250)⟩, ⟨269, true, (21461/125000)⟩, ⟨268, true, (27483/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 81, 11, 39, 93, 6], ⟨279, true, (86119/500000)⟩⟩, ⟨.polynomial 57, [11, 44, 95], ⟨25, true, (340149/1000000)⟩⟩, ⟨.polynomial 58, [103, 11, 89], ⟨13, true, (338103/1000000)⟩⟩, ⟨.polynomial 42, [103, 100, 26], ⟨48, true, (327443/1000000)⟩⟩, ⟨.polynomial 43, [103, 5, 88], ⟨15, true, (84713/250000)⟩⟩, ⟨.polynomial 44, [48, 102, 27], ⟨58, true, (104981/250000)⟩⟩, ⟨.polynomial 46, [26, 14, 93], ⟨123, true, (16409/40000)⟩⟩, ⟨.polynomial 68, [49, 15, 54], ⟨124, true, (52949/100000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (52949/100000)⟩, ⟨123, true, (16409/40000)⟩, ⟨58, true, (104981/250000)⟩, ⟨15, true, (84713/250000)⟩, ⟨48, true, (327443/1000000)⟩, ⟨13, true, (338103/1000000)⟩, ⟨25, true, (340149/1000000)⟩, ⟨279, true, (86119/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨124, true, (52949/100000)⟩, ⟨123, true, (16409/40000)⟩, ⟨58, true, (104981/250000)⟩, ⟨15, true, (84713/250000)⟩, ⟨48, true, (327443/1000000)⟩, ⟨13, true, (338103/1000000)⟩, ⟨25, true, (340149/1000000)⟩, ⟨279, true, (86119/500000)⟩, ⟨127, true, (120847/500000)⟩, ⟨17, true, (38213/250000)⟩, ⟨27, true, (42479/250000)⟩, ⟨569, false, (488301/1000000)⟩, ⟨156, false, (265211/500000)⟩, ⟨168, false, (12751/31250)⟩, ⟨268, true, (27483/250000)⟩, ⟨126, true, (185311/1000000)⟩, ⟨16, true, (152103/1000000)⟩, ⟨579, true, (5697/50000)⟩, ⟨578, true, (173559/1000000)⟩, ⟨378, true, (51893/500000)⟩, ⟨347, true, (244177/1000000)⟩, ⟨127, false, (206421/500000)⟩, ⟨237, false, (158121/250000)⟩, ⟨346, true, (151697/1000000)⟩, ⟨368, true, (96559/1000000)⟩, ⟨467, true, (175737/1000000)⟩, ⟨236, true, (65957/500000)⟩, ⟨678, true, (137109/1000000)⟩, ⟨156, true, (384609/1000000)⟩, ⟨134, false, (327809/500000)⟩, ⟨145, true, (172191/500000)⟩, ⟨257, true, (329813/1000000)⟩, ⟨178, true, (117973/1000000)⟩, ⟨258, true, (45407/200000)⟩, ⟨168, true, (101043/1000000)⟩, ⟨246, true, (61041/500000)⟩, ⟨129, true, (7189/62500)⟩, ⟨14, true, (293929/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 36, 39, 45, 48, 49, 50, 53, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [35, 67, 25], ⟨247, true, (390819/1000000)⟩⟩, ⟨.polynomial 2, [44, 8, 18], ⟨257, false, (466811/1000000)⟩⟩, ⟨.polynomial 48, [17, 16, 36], ⟨128, true, (198143/500000)⟩⟩, ⟨.polynomial 49, [70, 17, 30], ⟨278, true, (340041/1000000)⟩⟩, ⟨.polynomial 51, [63, 22, 36], ⟨158, true, (96133/250000)⟩⟩, ⟨.polynomial 3, [11, 41, 83, 73, 49], ⟨29, true, (24811/200000)⟩⟩, ⟨.polynomial 59, [12, 73, 16, 75, 4], ⟨26, true, (101617/1000000)⟩⟩, ⟨.polynomial 4, [77, 74, 76, 15, 5], ⟨126, true, (46603/250000)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (46603/250000)⟩, ⟨26, true, (101617/1000000)⟩, ⟨29, true, (24811/200000)⟩, ⟨158, true, (96133/250000)⟩, ⟨278, true, (340041/1000000)⟩, ⟨128, true, (198143/500000)⟩, ⟨257, false, (466811/1000000)⟩, ⟨247, true, (390819/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [77, 4, 41, 75, 6], ⟨268, true, (4519/40000)⟩⟩, ⟨.polynomial 5, [78, 16, 77, 76, 7], ⟨269, true, (6903/40000)⟩⟩, ⟨.polynomial 6, [11, 74, 81, 75, 50], ⟨234, true, (114247/1000000)⟩⟩, ⟨.polynomial 6, [12, 75, 82, 76, 60], ⟨138, true, (59721/500000)⟩⟩, ⟨.polynomial 61, [78, 0, 76, 75, 41], ⟨358, true, (48817/500000)⟩⟩, ⟨.polynomial 69, [50, 74, 17, 43, 65], ⟨148, true, (50761/250000)⟩⟩, ⟨.polynomial 70, [3, 0, 14, 78, 43], ⟨248, true, (11049/100000)⟩⟩, ⟨.polynomial 71, [85, 76, 48, 45, 53], ⟨245, true, (86363/500000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (86363/500000)⟩, ⟨248, true, (11049/100000)⟩, ⟨148, true, (50761/250000)⟩, ⟨358, true, (48817/500000)⟩, ⟨138, true, (59721/500000)⟩, ⟨234, true, (114247/1000000)⟩, ⟨269, true, (6903/40000)⟩, ⟨268, true, (4519/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [47, 11, 49, 75, 60], ⟨578, true, (22129/125000)⟩⟩, ⟨.polynomial 63, [22, 47, 20, 82, 58], ⟨14, true, (75487/250000)⟩⟩, ⟨.polynomial 64, [19, 78, 26, 83, 64], ⟨137, true, (32829/200000)⟩⟩, ⟨.polynomial 10, [84, 47, 81, 49, 60], ⟨146, true, (228481/1000000)⟩⟩, ⟨.polynomial 12, [19, 79, 51, 80, 41], ⟨457, true, (32467/200000)⟩⟩, ⟨.polynomial 14, [15, 79, 94, 89, 72], ⟨129, true, (115273/1000000)⟩⟩, ⟨.polynomial 15, [90, 78, 12, 39, 33], ⟨279, true, (34489/200000)⟩⟩, ⟨.polynomial 65, [89, 39, 53, 99, 86, 98, 52], ⟨56, true, (76319/500000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (76319/500000)⟩, ⟨279, true, (34489/200000)⟩, ⟨129, true, (115273/1000000)⟩, ⟨457, true, (32467/200000)⟩, ⟨146, true, (228481/1000000)⟩, ⟨137, true, (32829/200000)⟩, ⟨14, true, (75487/250000)⟩, ⟨578, true, (22129/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [90, 16, 54, 50, 89, 93, 65], ⟨246, true, (124509/1000000)⟩⟩, ⟨.polynomial 53, [87, 21, 49, 33, 13, 92, 47], ⟨168, true, (5223/50000)⟩⟩, ⟨.polynomial 21, [96, 90, 21, 15, 23, 92, 55], ⟨258, true, (48021/200000)⟩⟩, ⟨.polynomial 24, [96, 8, 94, 90, 58, 89, 74], ⟨567, true, (1803/12500)⟩⟩, ⟨.polynomial 55, [12, 90, 58, 54, 98, 51, 74], ⟨356, true, (190269/1000000)⟩⟩, ⟨.polynomial 72, [87, 55, 7, 0, 97, 91, 73], ⟨369, true, (59081/500000)⟩⟩, ⟨.polynomial 73, [94, 22, 15, 92, 101, 10, 43], ⟨234, true, (119747/1000000)⟩⟩, ⟨.polynomial 56, [92, 40, 33, 91, 35, 90, 83], ⟨178, true, (121333/1000000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (121333/1000000)⟩, ⟨234, true, (119747/1000000)⟩, ⟨369, true, (59081/500000)⟩, ⟨356, true, (190269/1000000)⟩, ⟨567, true, (1803/12500)⟩, ⟨258, true, (48021/200000)⟩, ⟨168, true, (5223/50000)⟩, ⟨246, true, (124509/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨178, true, (121333/1000000)⟩, ⟨234, true, (119747/1000000)⟩, ⟨369, true, (59081/500000)⟩, ⟨356, true, (190269/1000000)⟩, ⟨567, true, (1803/12500)⟩, ⟨258, true, (48021/200000)⟩, ⟨168, true, (5223/50000)⟩, ⟨246, true, (124509/1000000)⟩, ⟨56, true, (76319/500000)⟩, ⟨279, true, (34489/200000)⟩, ⟨129, true, (115273/1000000)⟩, ⟨457, true, (32467/200000)⟩, ⟨146, true, (228481/1000000)⟩, ⟨14, true, (75487/250000)⟩, ⟨578, true, (22129/125000)⟩, ⟨358, true, (48817/500000)⟩, ⟨138, true, (59721/500000)⟩, ⟨268, true, (4519/40000)⟩, ⟨126, true, (46603/250000)⟩, ⟨26, true, (101617/1000000)⟩, ⟨15, true, (84713/250000)⟩, ⟨48, true, (327443/1000000)⟩, ⟨127, true, (120847/500000)⟩, ⟨17, true, (38213/250000)⟩, ⟨27, true, (42479/250000)⟩, ⟨156, false, (265211/500000)⟩, ⟨16, true, (152103/1000000)⟩, ⟨579, true, (5697/50000)⟩, ⟨378, true, (51893/500000)⟩, ⟨347, true, (244177/1000000)⟩, ⟨467, true, (175737/1000000)⟩, ⟨236, true, (65957/500000)⟩, ⟨678, true, (137109/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 23, 24, 25, 35, 36, 40, 41, 42, 44, 48, 49, 51, 52, 57, 58, 59, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [19, 69, 7], ⟨24, true, (159563/500000)⟩⟩, ⟨.polynomial 28, [20, 9, 64], ⟨25, true, (69451/200000)⟩⟩, ⟨.polynomial 33, [33, 20, 58], ⟨123, true, (205663/500000)⟩⟩, ⟨.polynomial 34, [10, 64, 33], ⟨247, true, (196623/500000)⟩⟩, ⟨.polynomial 35, [67, 65, 8], ⟨257, true, (1032/3125)⟩⟩, ⟨.polynomial 36, [42, 14, 32], ⟨257, false, (116651/250000)⟩⟩, ⟨.polynomial 67, [67, 23, 38], ⟨278, true, (85771/250000)⟩⟩, ⟨.polynomial 37, [18, 61, 60], ⟨145, true, (69667/200000)⟩⟩]
def state31 : List Endpoint := [⟨145, true, (69667/200000)⟩, ⟨278, true, (85771/250000)⟩, ⟨257, false, (116651/250000)⟩, ⟨257, true, (1032/3125)⟩, ⟨247, true, (196623/500000)⟩, ⟨123, true, (205663/500000)⟩, ⟨25, true, (69451/200000)⟩, ⟨24, true, (159563/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [61, 22, 8], ⟨158, true, (78273/200000)⟩⟩, ⟨.polynomial 40, [13, 36, 59], ⟨569, true, (17559/50000)⟩⟩, ⟨.polynomial 74, [1, 35], ⟨568, true, (188443/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (130333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [61, 19, 81, 31, 32, 76, 4], ⟨156, true, (97029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 16, 21, 83, 34, 71, 68], ⟨468, true, (35973/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 20, 80, 40, 87, 11, 79], ⟨236, true, (26463/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [56, 71, 33, 0, 11, 44, 69], ⟨467, true, (178007/1000000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (178007/1000000)⟩, ⟨236, true, (26463/200000)⟩, ⟨468, true, (35973/250000)⟩, ⟨156, true, (97029/250000)⟩, ⟨134, false, (130333/200000)⟩, ⟨568, true, (188443/1000000)⟩, ⟨569, true, (17559/50000)⟩, ⟨158, true, (78273/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 72, 34, 1, 9, 44, 16], ⟨678, true, (141023/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [55, 4, 35, 80, 18, 77, 76], ⟨346, true, (155939/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [56, 5, 36, 81, 83, 33, 34], ⟨368, true, (6061/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [57, 72, 41, 14, 61, 60], ⟨237, false, (632437/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [58, 73, 42, 15, 58], ⟨127, false, (82483/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 74, 43, 16, 22, 81, 80], ⟨347, true, (246373/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [60, 75, 44, 17, 87, 37, 38], ⟨378, true, (104789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [61, 76, 45, 18, 28, 14], ⟨578, true, (181383/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (181383/1000000)⟩, ⟨378, true, (104789/1000000)⟩, ⟨347, true, (246373/1000000)⟩, ⟨127, false, (82483/200000)⟩, ⟨237, false, (632437/1000000)⟩, ⟨368, true, (6061/62500)⟩, ⟨346, true, (155939/1000000)⟩, ⟨678, true, (141023/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [62, 77, 46, 19, 86, 76], ⟨579, true, (113987/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 29, 86, 88, 23, 49], ⟨26, true, (51539/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 30, 87, 89, 74, 94], ⟨56, false, (396413/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 31, 88, 90, 99, 47, 50], ⟨16, true, (15393/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 32, 89, 91, 92, 50], ⟨126, true, (37299/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [23, 33, 90, 92, 34, 22], ⟨268, true, (29059/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [24, 34, 91, 93, 92, 39], ⟨269, true, (172693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [25, 35, 92, 94, 67, 22, 31], ⟨168, false, (80513/200000)⟩⟩]
def state34 : List Endpoint := [⟨168, false, (80513/200000)⟩, ⟨269, true, (172693/1000000)⟩, ⟨268, true, (29059/250000)⟩, ⟨126, true, (37299/200000)⟩, ⟨16, true, (15393/100000)⟩, ⟨56, false, (396413/1000000)⟩, ⟨26, true, (51539/500000)⟩, ⟨579, true, (113987/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [69, 22, 1, 95, 70, 84], ⟨156, false, (529307/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [70, 23, 2, 96, 70], ⟨569, false, (7614/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [68, 87, 88, 45, 33, 32, 106], ⟨27, true, (172411/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 85, 10, 39, 55, 7, 102], ⟨17, true, (154173/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 86, 11, 40, 100, 7, 46], ⟨127, true, (121191/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 87, 12, 41, 99, 6], ⟨279, true, (34569/200000)⟩⟩, ⟨.polynomial 57, [12, 46, 101], ⟨25, true, (87179/250000)⟩⟩, ⟨.polynomial 42, [108, 105, 25], ⟨48, true, (82473/250000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (82473/250000)⟩, ⟨25, true, (87179/250000)⟩, ⟨279, true, (34569/200000)⟩, ⟨127, true, (121191/500000)⟩, ⟨17, true, (154173/1000000)⟩, ⟨27, true, (172411/1000000)⟩, ⟨569, false, (7614/15625)⟩, ⟨156, false, (529307/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨48, true, (82473/250000)⟩, ⟨25, true, (87179/250000)⟩, ⟨279, true, (34569/200000)⟩, ⟨127, true, (121191/500000)⟩, ⟨17, true, (154173/1000000)⟩, ⟨27, true, (172411/1000000)⟩, ⟨569, false, (7614/15625)⟩, ⟨156, false, (529307/1000000)⟩, ⟨168, false, (80513/200000)⟩, ⟨269, true, (172693/1000000)⟩, ⟨268, true, (29059/250000)⟩, ⟨126, true, (37299/200000)⟩, ⟨16, true, (15393/100000)⟩, ⟨56, false, (396413/1000000)⟩, ⟨579, true, (113987/1000000)⟩, ⟨578, true, (181383/1000000)⟩, ⟨378, true, (104789/1000000)⟩, ⟨347, true, (246373/1000000)⟩, ⟨127, false, (82483/200000)⟩, ⟨237, false, (632437/1000000)⟩, ⟨368, true, (6061/62500)⟩, ⟨346, true, (155939/1000000)⟩, ⟨678, true, (141023/1000000)⟩, ⟨467, true, (178007/1000000)⟩, ⟨236, true, (26463/200000)⟩, ⟨156, true, (97029/250000)⟩, ⟨134, false, (130333/200000)⟩, ⟨568, true, (188443/1000000)⟩, ⟨145, true, (69667/200000)⟩, ⟨257, true, (1032/3125)⟩, ⟨178, true, (121333/1000000)⟩, ⟨234, true, (119747/1000000)⟩, ⟨369, true, (59081/500000)⟩, ⟨258, true, (48021/200000)⟩, ⟨168, true, (5223/50000)⟩, ⟨246, true, (124509/1000000)⟩, ⟨56, true, (76319/500000)⟩, ⟨129, true, (115273/1000000)⟩, ⟨146, true, (228481/1000000)⟩, ⟨14, true, (75487/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 35, 40, 41, 42, 45, 46, 47, 48, 50, 52, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 43, [75, 4, 60], ⟨15, true, (340173/1000000)⟩⟩, ⟨.polynomial 44, [37, 74, 28], ⟨58, true, (434081/1000000)⟩⟩, ⟨.polynomial 46, [26, 13, 65], ⟨123, true, (41181/100000)⟩⟩, ⟨.polynomial 75, [27, 12, 35], ⟨239, true, (42317/100000)⟩⟩, ⟨.polynomial 68, [39, 15, 42], ⟨124, true, (107897/200000)⟩⟩, ⟨.polynomial 47, [40, 73, 28], ⟨247, true, (98879/250000)⟩⟩, ⟨.polynomial 2, [50, 8, 20], ⟨257, false, (466157/1000000)⟩⟩, ⟨.polynomial 48, [18, 17, 41], ⟨128, true, (407191/1000000)⟩⟩]
def state36 : List Endpoint := [⟨128, true, (407191/1000000)⟩, ⟨257, false, (466157/1000000)⟩, ⟨247, true, (98879/250000)⟩, ⟨124, true, (107897/200000)⟩, ⟨239, true, (42317/100000)⟩, ⟨123, true, (41181/100000)⟩, ⟨58, true, (434081/1000000)⟩, ⟨15, true, (340173/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [76, 18, 30], ⟨278, true, (350259/1000000)⟩⟩, ⟨.polynomial 51, [69, 24, 39], ⟨158, true, (98929/250000)⟩⟩, ⟨.polynomial 3, [11, 47, 89, 79, 55], ⟨29, true, (62669/500000)⟩⟩, ⟨.polynomial 59, [12, 79, 16, 81, 4], ⟨26, true, (51983/500000)⟩⟩, ⟨.polynomial 4, [83, 80, 82, 15, 5], ⟨126, true, (186811/1000000)⟩⟩, ⟨.polynomial 60, [83, 4, 46, 81, 6], ⟨268, true, (117779/1000000)⟩⟩, ⟨.polynomial 5, [84, 16, 83, 82, 7], ⟨269, true, (86469/500000)⟩⟩, ⟨.polynomial 6, [12, 80, 87, 81, 65], ⟨138, true, (23933/200000)⟩⟩]
def state37 : List Endpoint := [⟨138, true, (23933/200000)⟩, ⟨269, true, (86469/500000)⟩, ⟨268, true, (117779/1000000)⟩, ⟨126, true, (186811/1000000)⟩, ⟨26, true, (51983/500000)⟩, ⟨29, true, (62669/500000)⟩, ⟨158, true, (98929/250000)⟩, ⟨278, true, (350259/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [83, 0, 81, 80, 42], ⟨358, true, (98269/1000000)⟩⟩, ⟨.polynomial 69, [56, 79, 17, 45, 70], ⟨148, true, (207237/1000000)⟩⟩, ⟨.polynomial 70, [49, 0, 13, 83, 44], ⟨248, true, (115071/1000000)⟩⟩, ⟨.polynomial 71, [90, 81, 52, 47, 59], ⟨245, true, (179321/1000000)⟩⟩, ⟨.polynomial 62, [49, 10, 53, 80, 65], ⟨578, true, (183103/1000000)⟩⟩, ⟨.polynomial 64, [18, 82, 24, 87, 68], ⟨137, true, (10291/62500)⟩⟩, ⟨.polynomial 10, [88, 47, 85, 50, 64], ⟨146, true, (4613/20000)⟩⟩, ⟨.polynomial 12, [17, 83, 52, 84, 41], ⟨457, true, (81829/500000)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (81829/500000)⟩, ⟨146, true, (4613/20000)⟩, ⟨137, true, (10291/62500)⟩, ⟨578, true, (183103/1000000)⟩, ⟨245, true, (179321/1000000)⟩, ⟨248, true, (115071/1000000)⟩, ⟨148, true, (207237/1000000)⟩, ⟨358, true, (98269/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 14, [13, 83, 98, 93, 76], ⟨129, true, (57727/500000)⟩⟩, ⟨.polynomial 15, [94, 82, 10, 39, 31], ⟨279, true, (86451/500000)⟩⟩, ⟨.polynomial 65, [93, 38, 54, 103, 90, 102, 52], ⟨56, true, (77237/500000)⟩⟩, ⟨.polynomial 76, [55, 100, 17, 103, 89, 39, 40], ⟨148, true, (210669/1000000)⟩⟩, ⟨.polynomial 20, [95, 15, 56, 52, 94, 98, 70], ⟨246, true, (125319/1000000)⟩⟩, ⟨.polynomial 53, [92, 20, 49, 32, 13, 97, 48], ⟨168, true, (26567/250000)⟩⟩, ⟨.polynomial 77, [97, 5, 58, 26, 96, 99, 76], ⟨135, true, (530787/1000000)⟩⟩, ⟨.polynomial 21, [102, 96, 21, 62, 23, 98, 57], ⟨258, true, (248929/1000000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (248929/1000000)⟩, ⟨135, true, (530787/1000000)⟩, ⟨168, true, (26567/250000)⟩, ⟨246, true, (125319/1000000)⟩, ⟨148, true, (210669/1000000)⟩, ⟨56, true, (77237/500000)⟩, ⟨279, true, (86451/500000)⟩, ⟨129, true, (57727/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨258, true, (248929/1000000)⟩, ⟨135, true, (530787/1000000)⟩, ⟨168, true, (26567/250000)⟩, ⟨246, true, (125319/1000000)⟩, ⟨148, true, (210669/1000000)⟩, ⟨56, true, (77237/500000)⟩, ⟨279, true, (86451/500000)⟩, ⟨129, true, (57727/500000)⟩, ⟨457, true, (81829/500000)⟩, ⟨146, true, (4613/20000)⟩, ⟨137, true, (10291/62500)⟩, ⟨578, true, (183103/1000000)⟩, ⟨245, true, (179321/1000000)⟩, ⟨248, true, (115071/1000000)⟩, ⟨358, true, (98269/1000000)⟩, ⟨138, true, (23933/200000)⟩, ⟨268, true, (117779/1000000)⟩, ⟨126, true, (186811/1000000)⟩, ⟨26, true, (51983/500000)⟩, ⟨58, true, (434081/1000000)⟩, ⟨15, true, (340173/1000000)⟩, ⟨48, true, (82473/250000)⟩, ⟨127, true, (121191/500000)⟩, ⟨17, true, (154173/1000000)⟩, ⟨27, true, (172411/1000000)⟩, ⟨156, false, (529307/1000000)⟩, ⟨168, false, (80513/200000)⟩, ⟨16, true, (15393/100000)⟩, ⟨579, true, (113987/1000000)⟩, ⟨378, true, (104789/1000000)⟩, ⟨347, true, (246373/1000000)⟩, ⟨346, true, (155939/1000000)⟩, ⟨678, true, (141023/1000000)⟩, ⟨467, true, (178007/1000000)⟩, ⟨236, true, (26463/200000)⟩, ⟨145, true, (69667/200000)⟩, ⟨257, true, (1032/3125)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 30, 31, 32, 35, 36, 37, 39, 40, 44, 46, 48, 49, 53, 54, 55, 56, 60, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [66, 10, 64, 1, 36, 60, 45], ⟨567, true, (14453/100000)⟩⟩, ⟨.polynomial 55, [13, 61, 36, 35, 68, 32, 45], ⟨356, true, (97541/500000)⟩⟩, ⟨.polynomial 72, [58, 36, 9, 0, 67, 62, 44], ⟨369, true, (118913/1000000)⟩⟩, ⟨.polynomial 73, [64, 20, 16, 63, 71, 12, 29], ⟨234, true, (7689/62500)⟩⟩, ⟨.polynomial 56, [63, 27, 23, 62, 25, 61, 54], ⟨178, true, (99/800)⟩⟩, ⟨.polynomial 27, [23, 77, 8], ⟨24, true, (64457/200000)⟩⟩, ⟨.polynomial 28, [24, 11, 72], ⟨25, true, (4393/12500)⟩⟩, ⟨.polynomial 33, [41, 24, 67], ⟨123, true, (206063/500000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (206063/500000)⟩, ⟨25, true, (4393/12500)⟩, ⟨24, true, (64457/200000)⟩, ⟨178, true, (99/800)⟩, ⟨234, true, (7689/62500)⟩, ⟨369, true, (118913/1000000)⟩, ⟨356, true, (97541/500000)⟩, ⟨567, true, (14453/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [11, 72, 41], ⟨247, true, (198163/500000)⟩⟩, ⟨.polynomial 35, [75, 73, 8], ⟨257, true, (33053/100000)⟩⟩, ⟨.polynomial 36, [51, 16, 38], ⟨257, false, (4661/10000)⟩⟩, ⟨.polynomial 67, [75, 27, 43], ⟨278, true, (175901/500000)⟩⟩, ⟨.polynomial 37, [20, 70, 69], ⟨145, true, (174829/500000)⟩⟩, ⟨.polynomial 39, [70, 24, 8], ⟨158, true, (399853/1000000)⟩⟩, ⟨.polynomial 40, [13, 42, 68], ⟨569, true, (351517/1000000)⟩⟩, ⟨.polynomial 74, [1, 40], ⟨568, true, (96483/500000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (96483/500000)⟩, ⟨569, true, (351517/1000000)⟩, ⟨158, true, (399853/1000000)⟩, ⟨145, true, (174829/500000)⟩, ⟨278, true, (175901/500000)⟩, ⟨257, false, (4661/10000)⟩, ⟨257, true, (33053/100000)⟩, ⟨247, true, (198163/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [3], ⟨134, false, (325171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [70, 20, 89, 35, 37, 84, 4], ⟨156, true, (389291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 16, 23, 91, 39, 79, 77], ⟨468, true, (5829/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 21, 88, 46, 95, 11, 87], ⟨236, true, (66207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [65, 80, 37, 0, 11, 50, 78], ⟨467, true, (89577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 81, 38, 1, 9, 50, 16], ⟨678, true, (717/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [64, 4, 39, 88, 18, 85, 84], ⟨346, true, (3953/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [65, 5, 40, 89, 91, 37, 38], ⟨368, true, (19429/200000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (19429/200000)⟩, ⟨346, true, (3953/25000)⟩, ⟨678, true, (717/5000)⟩, ⟨467, true, (89577/500000)⟩, ⟨236, true, (66207/500000)⟩, ⟨468, true, (5829/40000)⟩, ⟨156, true, (389291/1000000)⟩, ⟨134, false, (325171/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [66, 81, 46, 14, 70, 69], ⟨237, false, (158101/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [67, 82, 47, 15, 67], ⟨127, false, (3297/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 83, 48, 16, 22, 89, 88], ⟨347, true, (247517/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [69, 84, 49, 17, 95, 41, 42], ⟨378, true, (4203/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [70, 85, 50, 18, 28, 14], ⟨578, true, (92929/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [71, 86, 51, 19, 94, 85], ⟨579, true, (5701/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 29, 94, 96, 23, 54], ⟨26, true, (52261/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 30, 95, 97, 83, 102], ⟨56, false, (6189/15625)⟩⟩]
def state43 : List Endpoint := [⟨56, false, (6189/15625)⟩, ⟨26, true, (52261/500000)⟩, ⟨579, true, (5701/50000)⟩, ⟨578, true, (92929/500000)⟩, ⟨378, true, (4203/40000)⟩, ⟨347, true, (247517/1000000)⟩, ⟨127, false, (3297/8000)⟩, ⟨237, false, (158101/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 31, 96, 98, 107, 52, 55], ⟨16, true, (154523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 32, 97, 99, 100, 55], ⟨126, true, (93417/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [23, 33, 98, 100, 34, 22], ⟨268, true, (59931/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [24, 34, 99, 101, 100, 41], ⟨269, true, (172971/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [25, 35, 100, 102, 76, 22, 31], ⟨168, false, (399917/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [78, 22, 1, 103, 79, 93], ⟨156, false, (264499/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [79, 23, 2, 104, 79], ⟨569, false, (243509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [77, 96, 97, 47, 33, 32, 114], ⟨27, true, (1389/8000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (1389/8000)⟩, ⟨569, false, (243509/500000)⟩, ⟨156, false, (264499/500000)⟩, ⟨168, false, (399917/1000000)⟩, ⟨269, true, (172971/1000000)⟩, ⟨268, true, (59931/500000)⟩, ⟨126, true, (93417/500000)⟩, ⟨16, true, (154523/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨27, true, (1389/8000)⟩, ⟨569, false, (243509/500000)⟩, ⟨156, false, (264499/500000)⟩, ⟨168, false, (399917/1000000)⟩, ⟨269, true, (172971/1000000)⟩, ⟨268, true, (59931/500000)⟩, ⟨126, true, (93417/500000)⟩, ⟨16, true, (154523/1000000)⟩, ⟨56, false, (6189/15625)⟩, ⟨26, true, (52261/500000)⟩, ⟨579, true, (5701/50000)⟩, ⟨578, true, (92929/500000)⟩, ⟨378, true, (4203/40000)⟩, ⟨347, true, (247517/1000000)⟩, ⟨127, false, (3297/8000)⟩, ⟨237, false, (158101/250000)⟩, ⟨368, true, (19429/200000)⟩, ⟨346, true, (3953/25000)⟩, ⟨678, true, (717/5000)⟩, ⟨467, true, (89577/500000)⟩, ⟨236, true, (66207/500000)⟩, ⟨468, true, (5829/40000)⟩, ⟨156, true, (389291/1000000)⟩, ⟨134, false, (325171/500000)⟩, ⟨568, true, (96483/500000)⟩, ⟨145, true, (174829/500000)⟩, ⟨257, true, (33053/100000)⟩, ⟨178, true, (99/800)⟩, ⟨234, true, (7689/62500)⟩, ⟨369, true, (118913/1000000)⟩, ⟨567, true, (14453/100000)⟩, ⟨258, true, (248929/1000000)⟩, ⟨135, true, (530787/1000000)⟩, ⟨168, true, (26567/250000)⟩, ⟨246, true, (125319/1000000)⟩, ⟨148, true, (210669/1000000)⟩, ⟨56, true, (77237/500000)⟩, ⟨129, true, (57727/500000)⟩, ⟨146, true, (4613/20000)⟩, ⟨15, true, (340173/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 49, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 57, 10, 30, 39, 7, 73], ⟨17, true, (154603/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 58, 11, 31, 71, 7, 38], ⟨127, true, (242643/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 59, 12, 32, 70, 6], ⟨279, true, (8651/50000)⟩⟩, ⟨.polynomial 57, [12, 39, 72], ⟨25, true, (87999/250000)⟩⟩, ⟨.polynomial 42, [79, 76, 25], ⟨48, true, (13269/40000)⟩⟩, ⟨.polynomial 43, [79, 4, 65], ⟨15, true, (340603/1000000)⟩⟩, ⟨.polynomial 44, [42, 78, 30], ⟨58, true, (11011/25000)⟩⟩, ⟨.polynomial 46, [27, 13, 70], ⟨123, true, (51531/125000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (51531/125000)⟩, ⟨58, true, (11011/25000)⟩, ⟨15, true, (340603/1000000)⟩, ⟨48, true, (13269/40000)⟩, ⟨25, true, (87999/250000)⟩, ⟨279, true, (8651/50000)⟩, ⟨127, true, (242643/1000000)⟩, ⟨17, true, (154603/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 75, [28, 12, 37], ⟨239, true, (212149/500000)⟩⟩, ⟨.polynomial 68, [43, 15, 47], ⟨124, true, (542803/1000000)⟩⟩, ⟨.polynomial 47, [44, 77, 29], ⟨247, true, (397473/1000000)⟩⟩, ⟨.polynomial 2, [55, 8, 21], ⟨257, false, (465949/1000000)⟩⟩, ⟨.polynomial 48, [18, 17, 45], ⟨128, true, (103241/250000)⟩⟩, ⟨.polynomial 49, [80, 18, 31], ⟨278, true, (178131/500000)⟩⟩, ⟨.polynomial 51, [74, 25, 41], ⟨158, true, (25163/62500)⟩⟩, ⟨.polynomial 3, [11, 52, 93, 83, 60], ⟨29, true, (125867/1000000)⟩⟩]
def state46 : List Endpoint := [⟨29, true, (125867/1000000)⟩, ⟨158, true, (25163/62500)⟩, ⟨278, true, (178131/500000)⟩, ⟨128, true, (103241/250000)⟩, ⟨257, false, (465949/1000000)⟩, ⟨247, true, (397473/1000000)⟩, ⟨124, true, (542803/1000000)⟩, ⟨239, true, (212149/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 59, [12, 83, 16, 85, 4], ⟨26, true, (10491/100000)⟩⟩, ⟨.polynomial 4, [87, 84, 86, 15, 5], ⟨126, true, (186947/1000000)⟩⟩, ⟨.polynomial 60, [87, 4, 49, 85, 6], ⟨268, true, (120791/1000000)⟩⟩, ⟨.polynomial 5, [88, 16, 87, 86, 7], ⟨269, true, (3461/20000)⟩⟩, ⟨.polynomial 6, [12, 84, 91, 85, 70], ⟨138, true, (119727/1000000)⟩⟩, ⟨.polynomial 61, [87, 0, 85, 53, 44], ⟨358, true, (1233/12500)⟩⟩, ⟨.polynomial 70, [50, 57, 12, 86, 45], ⟨248, true, (117473/1000000)⟩⟩, ⟨.polynomial 71, [93, 85, 54, 48, 63], ⟨245, true, (2293/12500)⟩⟩]
def state47 : List Endpoint := [⟨245, true, (2293/12500)⟩, ⟨248, true, (117473/1000000)⟩, ⟨358, true, (1233/12500)⟩, ⟨138, true, (119727/1000000)⟩, ⟨269, true, (3461/20000)⟩, ⟨268, true, (120791/1000000)⟩, ⟨126, true, (186947/1000000)⟩, ⟨26, true, (10491/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [50, 9, 55, 84, 69], ⟨578, true, (46737/250000)⟩⟩, ⟨.polynomial 64, [17, 86, 23, 90, 72], ⟨137, true, (164833/1000000)⟩⟩, ⟨.polynomial 10, [91, 48, 89, 51, 68], ⟨146, true, (231377/1000000)⟩⟩, ⟨.polynomial 12, [16, 87, 53, 88, 41], ⟨457, true, (4107/25000)⟩⟩, ⟨.polynomial 14, [12, 87, 101, 96, 80], ⟨129, true, (14441/125000)⟩⟩, ⟨.polynomial 15, [97, 86, 9, 39, 30], ⟨279, true, (173039/1000000)⟩⟩, ⟨.polynomial 65, [96, 37, 55, 106, 62, 105, 53], ⟨56, true, (621/4000)⟩⟩, ⟨.polynomial 76, [56, 103, 16, 106, 93, 38, 39], ⟨148, true, (106453/500000)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (106453/500000)⟩, ⟨56, true, (621/4000)⟩, ⟨279, true, (173039/1000000)⟩, ⟨129, true, (14441/125000)⟩, ⟨457, true, (4107/25000)⟩, ⟨146, true, (231377/1000000)⟩, ⟨137, true, (164833/1000000)⟩, ⟨578, true, (46737/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [98, 14, 57, 52, 97, 101, 74], ⟨246, true, (62789/500000)⟩⟩, ⟨.polynomial 53, [96, 19, 49, 31, 12, 100, 48], ⟨168, true, (10727/100000)⟩⟩, ⟨.polynomial 77, [100, 5, 59, 25, 99, 102, 80], ⟨135, true, (265943/500000)⟩⟩, ⟨.polynomial 21, [105, 99, 20, 63, 22, 101, 58], ⟨258, true, (253829/1000000)⟩⟩, ⟨.polynomial 24, [105, 10, 103, 1, 62, 99, 84], ⟨567, true, (144751/1000000)⟩⟩, ⟨.polynomial 55, [13, 100, 62, 57, 107, 54, 84], ⟨356, true, (39497/200000)⟩⟩, ⟨.polynomial 72, [97, 58, 9, 0, 106, 101, 83], ⟨369, true, (119273/1000000)⟩⟩, ⟨.polynomial 73, [103, 21, 16, 102, 110, 12, 42], ⟨234, true, (62299/500000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (62299/500000)⟩, ⟨369, true, (119273/1000000)⟩, ⟨356, true, (39497/200000)⟩, ⟨567, true, (144751/1000000)⟩, ⟨258, true, (253829/1000000)⟩, ⟨135, true, (265943/500000)⟩, ⟨168, true, (10727/100000)⟩, ⟨246, true, (62789/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨234, true, (62299/500000)⟩, ⟨369, true, (119273/1000000)⟩, ⟨356, true, (39497/200000)⟩, ⟨567, true, (144751/1000000)⟩, ⟨258, true, (253829/1000000)⟩, ⟨135, true, (265943/500000)⟩, ⟨168, true, (10727/100000)⟩, ⟨246, true, (62789/500000)⟩, ⟨148, true, (106453/500000)⟩, ⟨56, true, (621/4000)⟩, ⟨279, true, (173039/1000000)⟩, ⟨129, true, (14441/125000)⟩, ⟨457, true, (4107/25000)⟩, ⟨146, true, (231377/1000000)⟩, ⟨578, true, (46737/250000)⟩, ⟨358, true, (1233/12500)⟩, ⟨138, true, (119727/1000000)⟩, ⟨268, true, (120791/1000000)⟩, ⟨126, true, (186947/1000000)⟩, ⟨26, true, (10491/100000)⟩, ⟨58, true, (11011/25000)⟩, ⟨15, true, (340603/1000000)⟩, ⟨48, true, (13269/40000)⟩, ⟨127, true, (242643/1000000)⟩, ⟨17, true, (154603/1000000)⟩, ⟨27, true, (1389/8000)⟩, ⟨156, false, (264499/500000)⟩, ⟨16, true, (154523/1000000)⟩, ⟨579, true, (5701/50000)⟩, ⟨378, true, (4203/40000)⟩, ⟨347, true, (247517/1000000)⟩, ⟨678, true, (717/5000)⟩, ⟨467, true, (89577/500000)⟩, ⟨236, true, (66207/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 33, 34, 35, 38, 39, 40, 42, 47, 50, 52, 53, 58, 59, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [56, 24, 20, 55, 22, 54, 47], ⟨178, true, (7807/62500)⟩⟩, ⟨.polynomial 27, [20, 70, 8], ⟨24, true, (10109/31250)⟩⟩, ⟨.polynomial 28, [21, 11, 65], ⟨25, true, (8829/25000)⟩⟩, ⟨.polynomial 33, [36, 21, 60], ⟨123, true, (412361/1000000)⟩⟩, ⟨.polynomial 34, [11, 65, 36], ⟨247, true, (99433/250000)⟩⟩, ⟨.polynomial 35, [68, 66, 8], ⟨257, true, (330751/1000000)⟩⟩, ⟨.polynomial 36, [44, 16, 34], ⟨257, false, (46593/100000)⟩⟩, ⟨.polynomial 67, [68, 24, 38], ⟨278, true, (357191/1000000)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (357191/1000000)⟩, ⟨257, false, (46593/100000)⟩, ⟨257, true, (330751/1000000)⟩, ⟨247, true, (99433/250000)⟩, ⟨123, true, (412361/1000000)⟩, ⟨25, true, (8829/25000)⟩, ⟨24, true, (10109/31250)⟩, ⟨178, true, (7807/62500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [20, 63, 62], ⟨145, true, (8757/25000)⟩⟩, ⟨.polynomial 39, [63, 23, 8], ⟨158, true, (20243/50000)⟩⟩, ⟨.polynomial 40, [13, 38, 61], ⟨569, true, (351771/1000000)⟩⟩, ⟨.polynomial 74, [1, 37], ⟨568, true, (39101/200000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (16243/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [63, 20, 82, 32, 34, 77, 4], ⟨156, true, (194853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 16, 23, 84, 36, 72, 70], ⟨468, true, (146787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 21, 81, 42, 88, 11, 80], ⟨236, true, (132443/1000000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (132443/1000000)⟩, ⟨468, true, (146787/1000000)⟩, ⟨156, true, (194853/500000)⟩, ⟨134, false, (16243/25000)⟩, ⟨568, true, (39101/200000)⟩, ⟨569, true, (351771/1000000)⟩, ⟨158, true, (20243/50000)⟩, ⟨145, true, (8757/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 73, 34, 0, 11, 46, 71], ⟨467, true, (44927/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 74, 35, 1, 9, 46, 16], ⟨678, true, (144581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [57, 4, 36, 81, 18, 78, 77], ⟨346, true, (3179/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [58, 5, 37, 82, 84, 34, 35], ⟨368, true, (24309/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [59, 74, 43, 14, 63, 62], ⟨237, false, (31619/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [60, 75, 44, 15, 60], ⟨127, false, (6436/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 76, 45, 16, 22, 82, 81], ⟨347, true, (247873/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [62, 77, 46, 17, 88, 38, 39], ⟨378, true, (1644/15625)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (1644/15625)⟩, ⟨347, true, (247873/1000000)⟩, ⟨127, false, (6436/15625)⟩, ⟨237, false, (31619/50000)⟩, ⟨368, true, (24309/250000)⟩, ⟨346, true, (3179/20000)⟩, ⟨678, true, (144581/1000000)⟩, ⟨467, true, (44927/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [63, 78, 47, 18, 28, 14], ⟨578, true, (188491/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [64, 79, 48, 19, 87, 78], ⟨579, true, (28511/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 29, 87, 89, 23, 51], ⟨26, true, (52573/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 30, 88, 90, 76, 95], ⟨56, false, (395989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 31, 89, 91, 100, 49, 52], ⟨16, true, (154717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 32, 90, 92, 93, 52], ⟨126, true, (93477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [23, 33, 91, 93, 34, 22], ⟨268, true, (3049/25000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [24, 34, 92, 94, 93, 41], ⟨269, true, (173061/1000000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (173061/1000000)⟩, ⟨268, true, (3049/25000)⟩, ⟨126, true, (93477/500000)⟩, ⟨16, true, (154717/1000000)⟩, ⟨56, false, (395989/1000000)⟩, ⟨26, true, (52573/500000)⟩, ⟨579, true, (28511/250000)⟩, ⟨578, true, (188491/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [25, 35, 93, 95, 69, 22, 31], ⟨168, false, (15941/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [71, 22, 1, 96, 72, 86], ⟨156, false, (264449/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [72, 23, 2, 97, 72], ⟨569, false, (30433/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [70, 89, 90, 47, 33, 32, 107], ⟨27, true, (43527/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 87, 10, 39, 57, 7, 103], ⟨17, true, (30949/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 88, 11, 40, 101, 7, 48], ⟨127, true, (242741/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 89, 12, 41, 100, 6], ⟨279, true, (86541/500000)⟩⟩, ⟨.polynomial 57, [12, 48, 102], ⟨25, true, (88349/250000)⟩⟩]
def state54 : List Endpoint := [⟨25, true, (88349/250000)⟩, ⟨279, true, (86541/500000)⟩, ⟨127, true, (242741/1000000)⟩, ⟨17, true, (30949/200000)⟩, ⟨27, true, (43527/250000)⟩, ⟨569, false, (30433/62500)⟩, ⟨156, false, (264449/500000)⟩, ⟨168, false, (15941/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨25, true, (88349/250000)⟩, ⟨279, true, (86541/500000)⟩, ⟨127, true, (242741/1000000)⟩, ⟨17, true, (30949/200000)⟩, ⟨27, true, (43527/250000)⟩, ⟨569, false, (30433/62500)⟩, ⟨156, false, (264449/500000)⟩, ⟨168, false, (15941/40000)⟩, ⟨269, true, (173061/1000000)⟩, ⟨268, true, (3049/25000)⟩, ⟨126, true, (93477/500000)⟩, ⟨16, true, (154717/1000000)⟩, ⟨56, false, (395989/1000000)⟩, ⟨579, true, (28511/250000)⟩, ⟨578, true, (188491/1000000)⟩, ⟨378, true, (1644/15625)⟩, ⟨347, true, (247873/1000000)⟩, ⟨127, false, (6436/15625)⟩, ⟨237, false, (31619/50000)⟩, ⟨368, true, (24309/250000)⟩, ⟨346, true, (3179/20000)⟩, ⟨678, true, (144581/1000000)⟩, ⟨467, true, (44927/250000)⟩, ⟨236, true, (132443/1000000)⟩, ⟨468, true, (146787/1000000)⟩, ⟨156, true, (194853/500000)⟩, ⟨134, false, (16243/25000)⟩, ⟨568, true, (39101/200000)⟩, ⟨145, true, (8757/25000)⟩, ⟨257, true, (330751/1000000)⟩, ⟨178, true, (7807/62500)⟩, ⟨234, true, (62299/500000)⟩, ⟨369, true, (119273/1000000)⟩, ⟨258, true, (253829/1000000)⟩, ⟨135, true, (265943/500000)⟩, ⟨168, true, (10727/100000)⟩, ⟨246, true, (62789/500000)⟩, ⟨148, true, (106453/500000)⟩, ⟨56, true, (621/4000)⟩, ⟨129, true, (14441/125000)⟩, ⟨146, true, (231377/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 34, 39, 40, 41, 44, 45, 46, 47, 48, 49, 51, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [76, 73, 24], ⟨48, true, (332787/1000000)⟩⟩, ⟨.polynomial 43, [76, 4, 62], ⟨15, true, (68149/200000)⟩⟩, ⟨.polynomial 44, [40, 75, 29], ⟨58, true, (88751/200000)⟩⟩, ⟨.polynomial 46, [26, 13, 67], ⟨123, true, (412397/1000000)⟩⟩, ⟨.polynomial 75, [27, 12, 36], ⟨239, true, (424777/1000000)⟩⟩, ⟨.polynomial 68, [41, 15, 45], ⟨124, true, (543909/1000000)⟩⟩, ⟨.polynomial 47, [42, 74, 28], ⟨247, true, (199143/500000)⟩⟩, ⟨.polynomial 2, [52, 8, 20], ⟨257, false, (465863/1000000)⟩⟩]
def state55 : List Endpoint := [⟨257, false, (465863/1000000)⟩, ⟨247, true, (199143/500000)⟩, ⟨124, true, (543909/1000000)⟩, ⟨239, true, (424777/1000000)⟩, ⟨123, true, (412397/1000000)⟩, ⟨58, true, (88751/200000)⟩, ⟨15, true, (68149/200000)⟩, ⟨48, true, (332787/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [18, 17, 43], ⟨128, true, (52023/125000)⟩⟩, ⟨.polynomial 49, [77, 18, 30], ⟨278, true, (359541/1000000)⟩⟩, ⟨.polynomial 51, [71, 24, 40], ⟨158, true, (406403/1000000)⟩⟩, ⟨.polynomial 3, [11, 50, 90, 80, 57], ⟨29, true, (126091/1000000)⟩⟩, ⟨.polynomial 59, [12, 80, 16, 82, 4], ⟨26, true, (21061/200000)⟩⟩, ⟨.polynomial 4, [84, 81, 83, 15, 5], ⟨126, true, (187001/1000000)⟩⟩, ⟨.polynomial 60, [84, 4, 47, 82, 6], ⟨268, true, (61223/500000)⟩⟩, ⟨.polynomial 5, [85, 16, 84, 83, 7], ⟨269, true, (34619/200000)⟩⟩]
def state56 : List Endpoint := [⟨269, true, (34619/200000)⟩, ⟨268, true, (61223/500000)⟩, ⟨126, true, (187001/1000000)⟩, ⟨26, true, (21061/200000)⟩, ⟨29, true, (126091/1000000)⟩, ⟨158, true, (406403/1000000)⟩, ⟨278, true, (359541/1000000)⟩, ⟨128, true, (52023/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 6, [12, 81, 88, 82, 67], ⟨138, true, (29937/250000)⟩⟩, ⟨.polynomial 61, [84, 0, 82, 51, 43], ⟨358, true, (6181/62500)⟩⟩, ⟨.polynomial 70, [49, 55, 12, 83, 44], ⟨248, true, (118683/1000000)⟩⟩, ⟨.polynomial 71, [90, 82, 52, 47, 60], ⟨245, true, (23213/125000)⟩⟩, ⟨.polynomial 62, [49, 9, 53, 81, 66], ⟨578, true, (94551/500000)⟩⟩, ⟨.polynomial 64, [17, 83, 23, 87, 69], ⟨137, true, (164897/1000000)⟩⟩, ⟨.polynomial 10, [88, 47, 86, 50, 65], ⟨146, true, (4633/20000)⟩⟩, ⟨.polynomial 12, [16, 84, 52, 85, 40], ⟨457, true, (82301/500000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (82301/500000)⟩, ⟨146, true, (4633/20000)⟩, ⟨137, true, (164897/1000000)⟩, ⟨578, true, (94551/500000)⟩, ⟨245, true, (23213/125000)⟩, ⟨248, true, (118683/1000000)⟩, ⟨358, true, (6181/62500)⟩, ⟨138, true, (29937/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 14, [12, 84, 98, 93, 77], ⟨129, true, (2889/25000)⟩⟩, ⟨.polynomial 15, [94, 83, 9, 38, 30], ⟨279, true, (17309/100000)⟩⟩, ⟨.polynomial 65, [93, 37, 54, 103, 60, 102, 52], ⟨56, true, (77841/500000)⟩⟩, ⟨.polynomial 76, [55, 100, 16, 103, 90, 38, 39], ⟨148, true, (107023/500000)⟩⟩, ⟨.polynomial 20, [95, 14, 56, 51, 94, 98, 71], ⟨246, true, (125691/1000000)⟩⟩, ⟨.polynomial 53, [93, 19, 48, 31, 12, 97, 47], ⟨168, true, (10781/100000)⟩⟩, ⟨.polynomial 77, [97, 5, 58, 25, 96, 99, 77], ⟨135, true, (532383/1000000)⟩⟩, ⟨.polynomial 21, [102, 96, 20, 62, 22, 98, 57], ⟨258, true, (256387/1000000)⟩⟩]
def state58 : List Endpoint := [⟨258, true, (256387/1000000)⟩, ⟨135, true, (532383/1000000)⟩, ⟨168, true, (10781/100000)⟩, ⟨246, true, (125691/1000000)⟩, ⟨148, true, (107023/500000)⟩, ⟨56, true, (77841/500000)⟩, ⟨279, true, (17309/100000)⟩, ⟨129, true, (2889/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨258, true, (256387/1000000)⟩, ⟨135, true, (532383/1000000)⟩, ⟨168, true, (10781/100000)⟩, ⟨246, true, (125691/1000000)⟩, ⟨148, true, (107023/500000)⟩, ⟨56, true, (77841/500000)⟩, ⟨279, true, (17309/100000)⟩, ⟨129, true, (2889/25000)⟩, ⟨457, true, (82301/500000)⟩, ⟨146, true, (4633/20000)⟩, ⟨137, true, (164897/1000000)⟩, ⟨578, true, (94551/500000)⟩, ⟨245, true, (23213/125000)⟩, ⟨248, true, (118683/1000000)⟩, ⟨358, true, (6181/62500)⟩, ⟨138, true, (29937/250000)⟩, ⟨268, true, (61223/500000)⟩, ⟨126, true, (187001/1000000)⟩, ⟨26, true, (21061/200000)⟩, ⟨58, true, (88751/200000)⟩, ⟨15, true, (68149/200000)⟩, ⟨48, true, (332787/1000000)⟩, ⟨127, true, (242741/1000000)⟩, ⟨17, true, (30949/200000)⟩, ⟨27, true, (43527/250000)⟩, ⟨156, false, (264449/500000)⟩, ⟨168, false, (15941/40000)⟩, ⟨16, true, (154717/1000000)⟩, ⟨579, true, (28511/250000)⟩, ⟨378, true, (1644/15625)⟩, ⟨347, true, (247873/1000000)⟩, ⟨346, true, (3179/20000)⟩, ⟨678, true, (144581/1000000)⟩, ⟨467, true, (44927/250000)⟩, ⟨236, true, (132443/1000000)⟩, ⟨145, true, (8757/25000)⟩, ⟨257, true, (330751/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 29, 30, 31, 34, 35, 36, 38, 39, 43, 45, 47, 48, 52, 53, 54, 55, 60, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 24, [65, 10, 63, 1, 36, 59, 45], ⟨567, true, (144861/1000000)⟩⟩, ⟨.polynomial 55, [13, 60, 36, 35, 67, 32, 45], ⟨356, true, (24811/125000)⟩⟩, ⟨.polynomial 72, [57, 36, 9, 0, 66, 61, 44], ⟨369, true, (119423/1000000)⟩⟩, ⟨.polynomial 73, [63, 20, 16, 62, 70, 12, 29], ⟨234, true, (7837/62500)⟩⟩, ⟨.polynomial 56, [62, 27, 23, 61, 25, 60, 53], ⟨178, true, (125521/1000000)⟩⟩, ⟨.polynomial 27, [23, 76, 8], ⟨24, true, (80999/250000)⟩⟩, ⟨.polynomial 28, [24, 11, 71], ⟨25, true, (353987/1000000)⟩⟩, ⟨.polynomial 33, [41, 24, 66], ⟨123, true, (103111/250000)⟩⟩]
def state59 : List Endpoint := [⟨123, true, (103111/250000)⟩, ⟨25, true, (353987/1000000)⟩, ⟨24, true, (80999/250000)⟩, ⟨178, true, (125521/1000000)⟩, ⟨234, true, (7837/62500)⟩, ⟨369, true, (119423/1000000)⟩, ⟨356, true, (24811/125000)⟩, ⟨567, true, (144861/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 34, [11, 71, 41], ⟨247, true, (398399/1000000)⟩⟩, ⟨.polynomial 35, [74, 72, 8], ⟨257, true, (330861/1000000)⟩⟩, ⟨.polynomial 36, [51, 16, 38], ⟨257, false, (93171/200000)⟩⟩, ⟨.polynomial 67, [74, 27, 43], ⟨278, true, (360027/1000000)⟩⟩, ⟨.polynomial 37, [20, 69, 68], ⟨145, true, (175301/500000)⟩⟩, ⟨.polynomial 39, [69, 24, 8], ⟨158, true, (407623/1000000)⟩⟩, ⟨.polynomial 40, [13, 42, 67], ⟨569, true, (70381/200000)⟩⟩, ⟨.polynomial 74, [1, 40], ⟨568, true, (196879/1000000)⟩⟩]
def state60 : List Endpoint := [⟨568, true, (196879/1000000)⟩, ⟨569, true, (70381/200000)⟩, ⟨158, true, (407623/1000000)⟩, ⟨145, true, (175301/500000)⟩, ⟨278, true, (360027/1000000)⟩, ⟨257, false, (93171/200000)⟩, ⟨257, true, (330861/1000000)⟩, ⟨247, true, (398399/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [3], ⟨134, false, (324699/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [69, 20, 88, 35, 37, 83, 4], ⟨156, true, (389861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 16, 23, 90, 39, 78, 76], ⟨468, true, (147301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 21, 87, 46, 94, 11, 86], ⟨236, true, (132453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [65, 79, 37, 0, 11, 50, 77], ⟨467, true, (35983/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 80, 38, 1, 9, 50, 16], ⟨678, true, (36299/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [64, 4, 39, 87, 18, 84, 83], ⟨346, true, (159321/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [65, 5, 40, 88, 90, 37, 38], ⟨368, true, (6081/62500)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (6081/62500)⟩, ⟨346, true, (159321/1000000)⟩, ⟨678, true, (36299/250000)⟩, ⟨467, true, (35983/200000)⟩, ⟨236, true, (132453/1000000)⟩, ⟨468, true, (147301/1000000)⟩, ⟨156, true, (389861/1000000)⟩, ⟨134, false, (324699/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [66, 80, 46, 14, 70, 69], ⟨237, false, (39523/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [67, 81, 47, 15, 67], ⟨127, false, (205897/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 82, 48, 16, 22, 88, 87], ⟨347, true, (248003/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [69, 83, 49, 17, 94, 41, 42], ⟨378, true, (105303/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [70, 84, 50, 18, 28, 14], ⟨578, true, (189923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [71, 85, 51, 19, 93, 84], ⟨579, true, (14257/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 29, 93, 95, 23, 54], ⟨26, true, (4217/40000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 30, 94, 96, 82, 101], ⟨56, false, (395941/1000000)⟩⟩]
def state62 : List Endpoint := [⟨56, false, (395941/1000000)⟩, ⟨26, true, (4217/40000)⟩, ⟨579, true, (14257/125000)⟩, ⟨578, true, (189923/1000000)⟩, ⟨378, true, (105303/1000000)⟩, ⟨347, true, (248003/1000000)⟩, ⟨127, false, (205897/500000)⟩, ⟨237, false, (39523/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 31, 95, 97, 106, 52, 55], ⟨16, true, (4837/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [22, 32, 96, 98, 99, 55], ⟨126, true, (46751/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [23, 33, 97, 99, 34, 22], ⟨268, true, (7691/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [24, 34, 98, 100, 99, 41], ⟨269, true, (173099/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [25, 35, 99, 101, 76, 22, 31], ⟨168, false, (397781/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [78, 22, 1, 102, 79, 92], ⟨156, false, (66107/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [79, 23, 2, 103, 79], ⟨569, false, (48689/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [77, 95, 96, 47, 33, 32, 113], ⟨27, true, (174329/1000000)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (174329/1000000)⟩, ⟨569, false, (48689/100000)⟩, ⟨156, false, (66107/125000)⟩, ⟨168, false, (397781/1000000)⟩, ⟨269, true, (173099/1000000)⟩, ⟨268, true, (7691/62500)⟩, ⟨126, true, (46751/250000)⟩, ⟨16, true, (4837/31250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨27, true, (174329/1000000)⟩, ⟨569, false, (48689/100000)⟩, ⟨156, false, (66107/125000)⟩, ⟨168, false, (397781/1000000)⟩, ⟨269, true, (173099/1000000)⟩, ⟨268, true, (7691/62500)⟩, ⟨126, true, (46751/250000)⟩, ⟨16, true, (4837/31250)⟩, ⟨56, false, (395941/1000000)⟩, ⟨26, true, (4217/40000)⟩, ⟨579, true, (14257/125000)⟩, ⟨578, true, (189923/1000000)⟩, ⟨378, true, (105303/1000000)⟩, ⟨347, true, (248003/1000000)⟩, ⟨127, false, (205897/500000)⟩, ⟨237, false, (39523/62500)⟩, ⟨368, true, (6081/62500)⟩, ⟨346, true, (159321/1000000)⟩, ⟨678, true, (36299/250000)⟩, ⟨467, true, (35983/200000)⟩, ⟨236, true, (132453/1000000)⟩, ⟨468, true, (147301/1000000)⟩, ⟨156, true, (389861/1000000)⟩, ⟨134, false, (324699/500000)⟩, ⟨568, true, (196879/1000000)⟩, ⟨145, true, (175301/500000)⟩, ⟨257, true, (330861/1000000)⟩, ⟨178, true, (125521/1000000)⟩, ⟨234, true, (7837/62500)⟩, ⟨369, true, (119423/1000000)⟩, ⟨567, true, (144861/1000000)⟩, ⟨258, true, (256387/1000000)⟩, ⟨135, true, (532383/1000000)⟩, ⟨168, true, (10781/100000)⟩, ⟨246, true, (125691/1000000)⟩, ⟨148, true, (107023/500000)⟩, ⟨56, true, (77841/500000)⟩, ⟨129, true, (2889/25000)⟩, ⟨146, true, (4633/20000)⟩, ⟨358, true, (6181/62500)⟩, ⟨15, true, (68149/200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 49, 54, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 57, 10, 30, 40, 7, 73], ⟨17, true, (77397/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 58, 11, 31, 71, 7, 38], ⟨127, true, (121391/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 59, 12, 32, 70, 6], ⟨279, true, (43277/250000)⟩⟩, ⟨.polynomial 57, [12, 39, 72], ⟨25, true, (354107/1000000)⟩⟩, ⟨.polynomial 42, [79, 76, 25], ⟨48, true, (333301/1000000)⟩⟩, ⟨.polynomial 43, [79, 4, 65], ⟨15, true, (170397/500000)⟩⟩, ⟨.polynomial 44, [42, 78, 30], ⟨58, true, (445561/1000000)⟩⟩, ⟨.polynomial 46, [27, 13, 70], ⟨123, true, (412457/1000000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (412457/1000000)⟩, ⟨58, true, (445561/1000000)⟩, ⟨15, true, (170397/500000)⟩, ⟨48, true, (333301/1000000)⟩, ⟨25, true, (354107/1000000)⟩, ⟨279, true, (43277/250000)⟩, ⟨127, true, (121391/500000)⟩, ⟨17, true, (77397/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 75, [28, 12, 37], ⟨239, true, (16999/40000)⟩⟩, ⟨.polynomial 68, [43, 15, 47], ⟨124, true, (108869/200000)⟩⟩, ⟨.polynomial 47, [44, 77, 29], ⟨247, true, (199303/500000)⟩⟩, ⟨.polynomial 2, [56, 8, 21], ⟨257, false, (18633/40000)⟩⟩, ⟨.polynomial 48, [18, 17, 45], ⟨128, true, (41787/100000)⟩⟩, ⟨.polynomial 49, [80, 18, 31], ⟨278, true, (90313/250000)⟩⟩, ⟨.polynomial 51, [74, 25, 41], ⟨158, true, (102111/250000)⟩⟩, ⟨.polynomial 3, [11, 52, 93, 83, 61], ⟨29, true, (126203/1000000)⟩⟩]
def state65 : List Endpoint := [⟨29, true, (126203/1000000)⟩, ⟨158, true, (102111/250000)⟩, ⟨278, true, (90313/250000)⟩, ⟨128, true, (41787/100000)⟩, ⟨257, false, (18633/40000)⟩, ⟨247, true, (199303/500000)⟩, ⟨124, true, (108869/200000)⟩, ⟨239, true, (16999/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 59, [12, 83, 16, 85, 4], ⟨26, true, (211/2000)⟩⟩, ⟨.polynomial 4, [87, 84, 86, 15, 5], ⟨126, true, (11689/62500)⟩⟩, ⟨.polynomial 60, [87, 4, 49, 85, 6], ⟨268, true, (123309/1000000)⟩⟩, ⟨.polynomial 5, [88, 16, 87, 86, 7], ⟨269, true, (86557/500000)⟩⟩, ⟨.polynomial 78, [12, 59, 91, 52, 70], ⟨138, true, (29981/250000)⟩⟩, ⟨.polynomial 61, [87, 0, 85, 53, 44], ⟨358, true, (1981/20000)⟩⟩, ⟨.polynomial 70, [50, 57, 12, 86, 45], ⟨248, true, (23857/200000)⟩⟩, ⟨.polynomial 71, [93, 85, 54, 48, 64], ⟨245, true, (23361/125000)⟩⟩]
def state66 : List Endpoint := [⟨245, true, (23361/125000)⟩, ⟨248, true, (23857/200000)⟩, ⟨358, true, (1981/20000)⟩, ⟨138, true, (29981/250000)⟩, ⟨269, true, (86557/500000)⟩, ⟨268, true, (123309/1000000)⟩, ⟨126, true, (11689/62500)⟩, ⟨26, true, (211/2000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 62, [50, 9, 55, 84, 70], ⟨578, true, (23781/125000)⟩⟩, ⟨.polynomial 64, [17, 86, 23, 90, 73], ⟨137, true, (41231/250000)⟩⟩, ⟨.polynomial 10, [91, 48, 89, 51, 69], ⟨146, true, (115881/500000)⟩⟩, ⟨.polynomial 12, [16, 87, 53, 88, 41], ⟨457, true, (164743/1000000)⟩⟩, ⟨.polynomial 14, [12, 87, 101, 96, 80], ⟨129, true, (4623/40000)⟩⟩, ⟨.polynomial 15, [97, 86, 9, 39, 30], ⟨279, true, (21639/125000)⟩⟩, ⟨.polynomial 65, [96, 37, 55, 106, 62, 105, 53], ⟨56, true, (155889/1000000)⟩⟩, ⟨.polynomial 76, [56, 103, 16, 106, 93, 38, 39], ⟨148, true, (214643/1000000)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (214643/1000000)⟩, ⟨56, true, (155889/1000000)⟩, ⟨279, true, (21639/125000)⟩, ⟨129, true, (4623/40000)⟩, ⟨457, true, (164743/1000000)⟩, ⟨146, true, (115881/500000)⟩, ⟨137, true, (41231/250000)⟩, ⟨578, true, (23781/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨148, true, (214643/1000000)⟩, ⟨56, true, (155889/1000000)⟩, ⟨279, true, (21639/125000)⟩, ⟨129, true, (4623/40000)⟩, ⟨457, true, (164743/1000000)⟩, ⟨146, true, (115881/500000)⟩, ⟨137, true, (41231/250000)⟩, ⟨578, true, (23781/125000)⟩, ⟨245, true, (23361/125000)⟩, ⟨248, true, (23857/200000)⟩, ⟨358, true, (1981/20000)⟩, ⟨138, true, (29981/250000)⟩, ⟨268, true, (123309/1000000)⟩, ⟨126, true, (11689/62500)⟩, ⟨26, true, (211/2000)⟩, ⟨158, true, (102111/250000)⟩, ⟨278, true, (90313/250000)⟩, ⟨128, true, (41787/100000)⟩, ⟨239, true, (16999/40000)⟩, ⟨58, true, (445561/1000000)⟩, ⟨15, true, (170397/500000)⟩, ⟨48, true, (333301/1000000)⟩, ⟨127, true, (121391/500000)⟩, ⟨17, true, (77397/500000)⟩, ⟨27, true, (174329/1000000)⟩, ⟨156, false, (66107/125000)⟩, ⟨168, false, (397781/1000000)⟩, ⟨16, true, (4837/31250)⟩, ⟨579, true, (14257/125000)⟩, ⟨378, true, (105303/1000000)⟩, ⟨347, true, (248003/1000000)⟩, ⟨237, false, (39523/62500)⟩, ⟨368, true, (6081/62500)⟩, ⟨346, true, (159321/1000000)⟩, ⟨678, true, (36299/250000)⟩, ⟨467, true, (35983/200000)⟩, ⟨236, true, (132453/1000000)⟩, ⟨134, false, (324699/500000)⟩, ⟨145, true, (175301/500000)⟩, ⟨257, true, (330861/1000000)⟩, ⟨234, true, (7837/62500)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 23, 25, 26, 27, 30, 31, 32, 34, 35, 39, 42, 44, 45, 47, 48, 49, 50, 51, 52, 55, 57, 58, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 20, [66, 13, 38, 36, 65, 69, 43], ⟨246, true, (125747/1000000)⟩⟩, ⟨.polynomial 53, [64, 17, 33, 23, 12, 68, 32], ⟨168, true, (108119/1000000)⟩⟩, ⟨.polynomial 77, [68, 5, 40, 20, 67, 70, 49], ⟨135, true, (26631/50000)⟩⟩, ⟨.polynomial 21, [73, 67, 18, 43, 20, 69, 40], ⟨258, true, (128863/500000)⟩⟩, ⟨.polynomial 24, [73, 10, 71, 1, 43, 67, 53], ⟨567, true, (144913/1000000)⟩⟩, ⟨.polynomial 55, [13, 68, 43, 41, 75, 38, 53], ⟨356, true, (2487/12500)⟩⟩, ⟨.polynomial 72, [65, 42, 9, 0, 74, 69, 52], ⟨369, true, (119493/1000000)⟩⟩, ⟨.polynomial 73, [71, 20, 16, 70, 78, 12, 33], ⟨234, true, (125799/1000000)⟩⟩]
def state68 : List Endpoint := [⟨234, true, (125799/1000000)⟩, ⟨369, true, (119493/1000000)⟩, ⟨356, true, (2487/12500)⟩, ⟨567, true, (144913/1000000)⟩, ⟨258, true, (128863/500000)⟩, ⟨135, true, (26631/50000)⟩, ⟨168, true, (108119/1000000)⟩, ⟨246, true, (125747/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 56, [70, 31, 27, 69, 29, 68, 61], ⟨178, true, (1573/12500)⟩⟩, ⟨.polynomial 27, [23, 84, 8], ⟨24, true, (324247/1000000)⟩⟩, ⟨.polynomial 28, [24, 11, 79], ⟨25, true, (354389/1000000)⟩⟩, ⟨.polynomial 33, [47, 24, 74], ⟨123, true, (412477/1000000)⟩⟩, ⟨.polynomial 34, [11, 79, 47], ⟨247, true, (199331/500000)⟩⟩, ⟨.polynomial 35, [82, 80, 8], ⟨257, true, (330913/1000000)⟩⟩, ⟨.polynomial 36, [59, 16, 42], ⟨257, false, (465821/1000000)⟩⟩, ⟨.polynomial 67, [82, 27, 49], ⟨278, true, (72301/200000)⟩⟩]
def state69 : List Endpoint := [⟨278, true, (72301/200000)⟩, ⟨257, false, (465821/1000000)⟩, ⟨257, true, (330913/1000000)⟩, ⟨247, true, (199331/500000)⟩, ⟨123, true, (412477/1000000)⟩, ⟨25, true, (354389/1000000)⟩, ⟨24, true, (324247/1000000)⟩, ⟨178, true, (1573/12500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 37, [20, 77, 76], ⟨145, true, (350743/1000000)⟩⟩, ⟨.polynomial 39, [77, 24, 8], ⟨158, true, (6392/15625)⟩⟩, ⟨.polynomial 40, [13, 46, 75], ⟨569, true, (351969/1000000)⟩⟩, ⟨.polynomial 74, [1, 44], ⟨568, true, (197603/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (649257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [77, 20, 96, 35, 41, 91, 4], ⟨156, true, (389921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 16, 23, 98, 43, 86, 84], ⟨468, true, (147547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 21, 95, 50, 102, 11, 94], ⟨236, true, (132457/1000000)⟩⟩]
def state70 : List Endpoint := [⟨236, true, (132457/1000000)⟩, ⟨468, true, (147547/1000000)⟩, ⟨156, true, (389921/1000000)⟩, ⟨134, false, (649257/1000000)⟩, ⟨568, true, (197603/1000000)⟩, ⟨569, true, (351969/1000000)⟩, ⟨158, true, (6392/15625)⟩, ⟨145, true, (350743/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 87, 37, 0, 11, 54, 85], ⟨467, true, (35999/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 88, 38, 1, 9, 54, 16], ⟨678, true, (72763/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [72, 4, 39, 95, 18, 92, 91], ⟨346, true, (159511/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [73, 5, 40, 96, 98, 37, 38], ⟨368, true, (1947/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [74, 88, 50, 14, 78, 77], ⟨237, false, (316181/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [75, 89, 51, 15, 75], ⟨127, false, (205871/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [76, 90, 52, 16, 22, 96, 95], ⟨347, true, (248067/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [77, 91, 53, 17, 102, 41, 42], ⟨378, true, (105419/1000000)⟩⟩]
def state71 : List Endpoint := [⟨378, true, (105419/1000000)⟩, ⟨347, true, (248067/1000000)⟩, ⟨127, false, (205871/500000)⟩, ⟨237, false, (316181/500000)⟩, ⟨368, true, (1947/20000)⟩, ⟨346, true, (159511/1000000)⟩, ⟨678, true, (72763/500000)⟩, ⟨467, true, (35999/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨378, true, (105419/1000000)⟩, ⟨347, true, (248067/1000000)⟩, ⟨127, false, (205871/500000)⟩, ⟨237, false, (316181/500000)⟩, ⟨368, true, (1947/20000)⟩, ⟨346, true, (159511/1000000)⟩, ⟨678, true, (72763/500000)⟩, ⟨467, true, (35999/200000)⟩, ⟨236, true, (132457/1000000)⟩, ⟨468, true, (147547/1000000)⟩, ⟨156, true, (389921/1000000)⟩, ⟨134, false, (649257/1000000)⟩, ⟨568, true, (197603/1000000)⟩, ⟨569, true, (351969/1000000)⟩, ⟨158, true, (6392/15625)⟩, ⟨145, true, (350743/1000000)⟩, ⟨278, true, (72301/200000)⟩, ⟨257, false, (465821/1000000)⟩, ⟨257, true, (330913/1000000)⟩, ⟨25, true, (354389/1000000)⟩, ⟨24, true, (324247/1000000)⟩, ⟨178, true, (1573/12500)⟩, ⟨234, true, (125799/1000000)⟩, ⟨369, true, (119493/1000000)⟩, ⟨567, true, (144913/1000000)⟩, ⟨258, true, (128863/500000)⟩, ⟨135, true, (26631/50000)⟩, ⟨168, true, (108119/1000000)⟩, ⟨246, true, (125747/1000000)⟩, ⟨148, true, (214643/1000000)⟩, ⟨56, true, (155889/1000000)⟩, ⟨279, true, (21639/125000)⟩, ⟨129, true, (4623/40000)⟩, ⟨457, true, (164743/1000000)⟩, ⟨146, true, (115881/500000)⟩, ⟨358, true, (1981/20000)⟩, ⟨15, true, (170397/500000)⟩, ⟨127, true, (121391/500000)⟩, ⟨17, true, (77397/500000)⟩, ⟨27, true, (174329/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 52, 54, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [45, 59, 37, 18, 25, 14], ⟨578, true, (95339/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [46, 60, 38, 19, 68, 59], ⟨579, true, (57031/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 26, 68, 70, 21, 41], ⟨26, true, (105557/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [20, 27, 69, 71, 80, 39, 41], ⟨16, true, (19351/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [21, 28, 70, 72, 73, 41], ⟨126, true, (93513/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [22, 29, 71, 73, 30, 21], ⟨268, true, (123627/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [23, 30, 72, 74, 73, 37], ⟨269, true, (43279/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [24, 31, 73, 75, 50, 21, 28], ⟨168, false, (397393/1000000)⟩⟩]
def state72 : List Endpoint := [⟨168, false, (397393/1000000)⟩, ⟨269, true, (43279/250000)⟩, ⟨268, true, (123627/1000000)⟩, ⟨126, true, (93513/500000)⟩, ⟨16, true, (19351/125000)⟩, ⟨26, true, (105557/1000000)⟩, ⟨579, true, (57031/500000)⟩, ⟨578, true, (95339/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [52, 21, 1, 76, 52], ⟨569, false, (486873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 68, 69, 42, 29, 28, 86], ⟨27, true, (174437/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 66, 8, 34, 46, 6, 82], ⟨17, true, (38703/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 67, 9, 35, 80, 6, 43], ⟨127, true, (242801/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 68, 10, 36, 79, 5], ⟨279, true, (173121/1000000)⟩⟩, ⟨.polynomial 57, [10, 43, 81], ⟨25, true, (177223/500000)⟩⟩, ⟨.polynomial 42, [88, 85, 23], ⟨48, true, (333547/1000000)⟩⟩, ⟨.polynomial 43, [88, 4, 74], ⟨15, true, (85203/250000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (85203/250000)⟩, ⟨48, true, (333547/1000000)⟩, ⟨25, true, (177223/500000)⟩, ⟨279, true, (173121/1000000)⟩, ⟨127, true, (242801/1000000)⟩, ⟨17, true, (38703/250000)⟩, ⟨27, true, (174437/1000000)⟩, ⟨569, false, (486873/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 44, [46, 87, 28], ⟨58, true, (111623/250000)⟩⟩, ⟨.polynomial 46, [25, 12, 79], ⟨123, true, (412483/1000000)⟩⟩, ⟨.polynomial 75, [26, 11, 41], ⟨239, true, (212533/500000)⟩⟩, ⟨.polynomial 68, [47, 14, 53], ⟨124, true, (108907/200000)⟩⟩, ⟨.polynomial 47, [48, 86, 27], ⟨247, true, (199371/500000)⟩⟩, ⟨.polynomial 2, [65, 8, 19], ⟨257, false, (232903/500000)⟩⟩, ⟨.polynomial 48, [17, 16, 49], ⟨128, true, (104693/250000)⟩⟩, ⟨.polynomial 49, [89, 17, 29], ⟨278, true, (362153/1000000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (362153/1000000)⟩, ⟨128, true, (104693/250000)⟩, ⟨257, false, (232903/500000)⟩, ⟨247, true, (199371/500000)⟩, ⟨124, true, (108907/200000)⟩, ⟨239, true, (212533/500000)⟩, ⟨123, true, (412483/1000000)⟩, ⟨58, true, (111623/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 51, [83, 23, 45], ⟨158, true, (204759/500000)⟩⟩, ⟨.polynomial 3, [11, 57, 102, 92, 70], ⟨29, true, (7891/62500)⟩⟩, ⟨.polynomial 59, [12, 92, 16, 94, 4], ⟨26, true, (105593/1000000)⟩⟩, ⟨.polynomial 4, [96, 93, 95, 15, 5], ⟨126, true, (46759/250000)⟩⟩, ⟨.polynomial 60, [96, 4, 53, 94, 6], ⟨268, true, (123761/1000000)⟩⟩, ⟨.polynomial 5, [97, 16, 96, 95, 7], ⟨269, true, (43281/250000)⟩⟩, ⟨.polynomial 78, [12, 65, 100, 56, 79], ⟨138, true, (120041/1000000)⟩⟩, ⟨.polynomial 61, [96, 0, 94, 57, 42], ⟨358, true, (99127/1000000)⟩⟩]
def state75 : List Endpoint := [⟨358, true, (99127/1000000)⟩, ⟨138, true, (120041/1000000)⟩, ⟨269, true, (43281/250000)⟩, ⟨268, true, (123761/1000000)⟩, ⟨126, true, (46759/250000)⟩, ⟨26, true, (105593/1000000)⟩, ⟨29, true, (7891/62500)⟩, ⟨158, true, (204759/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨358, true, (99127/1000000)⟩, ⟨138, true, (120041/1000000)⟩, ⟨269, true, (43281/250000)⟩, ⟨268, true, (123761/1000000)⟩, ⟨126, true, (46759/250000)⟩, ⟨26, true, (105593/1000000)⟩, ⟨29, true, (7891/62500)⟩, ⟨158, true, (204759/500000)⟩, ⟨278, true, (362153/1000000)⟩, ⟨128, true, (104693/250000)⟩, ⟨247, true, (199371/500000)⟩, ⟨124, true, (108907/200000)⟩, ⟨239, true, (212533/500000)⟩, ⟨123, true, (412483/1000000)⟩, ⟨58, true, (111623/250000)⟩, ⟨15, true, (85203/250000)⟩, ⟨48, true, (333547/1000000)⟩, ⟨127, true, (242801/1000000)⟩, ⟨17, true, (38703/250000)⟩, ⟨27, true, (174437/1000000)⟩, ⟨569, false, (486873/1000000)⟩, ⟨168, false, (397393/1000000)⟩, ⟨16, true, (19351/125000)⟩, ⟨579, true, (57031/500000)⟩, ⟨378, true, (105419/1000000)⟩, ⟨347, true, (248067/1000000)⟩, ⟨127, false, (205871/500000)⟩, ⟨237, false, (316181/500000)⟩, ⟨368, true, (1947/20000)⟩, ⟨346, true, (159511/1000000)⟩, ⟨678, true, (72763/500000)⟩, ⟨467, true, (35999/200000)⟩, ⟨236, true, (132457/1000000)⟩, ⟨156, true, (389921/1000000)⟩, ⟨134, false, (649257/1000000)⟩, ⟨145, true, (350743/1000000)⟩, ⟨257, true, (330913/1000000)⟩, ⟨234, true, (125799/1000000)⟩, ⟨258, true, (128863/500000)⟩, ⟨135, true, (26631/50000)⟩, ⟨148, true, (214643/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 47, 50, 54, 57, 58, 61, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 70, [37, 40, 11, 63, 34], ⟨248, true, (29897/250000)⟩⟩, ⟨.polynomial 71, [70, 62, 39, 36, 42], ⟨245, true, (3/16)⟩⟩, ⟨.polynomial 62, [38, 9, 40, 61, 47], ⟨578, true, (2982/15625)⟩⟩, ⟨.polynomial 64, [16, 63, 20, 67, 50], ⟨137, true, (164937/1000000)⟩⟩, ⟨.polynomial 10, [68, 37, 66, 39, 47], ⟨146, true, (115903/500000)⟩⟩, ⟨.polynomial 12, [15, 64, 41, 65, 31], ⟨457, true, (82403/500000)⟩⟩, ⟨.polynomial 14, [12, 64, 78, 73, 57], ⟨129, true, (115583/1000000)⟩⟩, ⟨.polynomial 15, [74, 63, 9, 30, 27], ⟨279, true, (86561/500000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (86561/500000)⟩, ⟨129, true, (115583/1000000)⟩, ⟨457, true, (82403/500000)⟩, ⟨146, true, (115903/500000)⟩, ⟨137, true, (164937/1000000)⟩, ⟨578, true, (2982/15625)⟩, ⟨245, true, (3/16)⟩, ⟨248, true, (29897/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 65, [73, 30, 43, 83, 47, 82, 42], ⟨56, true, (77991/500000)⟩⟩, ⟨.polynomial 20, [74, 13, 44, 41, 73, 77, 52], ⟨246, true, (125771/1000000)⟩⟩, ⟨.polynomial 53, [72, 18, 38, 27, 11, 76, 37], ⟨168, true, (108293/1000000)⟩⟩, ⟨.polynomial 77, [76, 4, 46, 23, 75, 78, 57], ⟨135, true, (266363/500000)⟩⟩, ⟨.polynomial 21, [81, 75, 19, 49, 21, 77, 46], ⟨258, true, (129209/500000)⟩⟩, ⟨.polynomial 24, [81, 9, 79, 1, 49, 75, 61], ⟨567, true, (72469/500000)⟩⟩, ⟨.polynomial 55, [12, 76, 49, 46, 83, 43, 61], ⟨356, true, (99599/500000)⟩⟩, ⟨.polynomial 72, [73, 47, 8, 0, 82, 77, 60], ⟨369, true, (14941/125000)⟩⟩]
def state77 : List Endpoint := [⟨369, true, (14941/125000)⟩, ⟨356, true, (99599/500000)⟩, ⟨567, true, (72469/500000)⟩, ⟨258, true, (129209/500000)⟩, ⟨135, true, (266363/500000)⟩, ⟨168, true, (108293/1000000)⟩, ⟨246, true, (125771/1000000)⟩, ⟨56, true, (77991/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 73, [79, 20, 15, 78, 86, 11, 37], ⟨234, true, (63003/500000)⟩⟩, ⟨.polynomial 56, [78, 35, 31, 77, 33, 76, 69], ⟨178, true, (126001/1000000)⟩⟩, ⟨.polynomial 27, [23, 92, 8], ⟨24, true, (81091/250000)⟩⟩, ⟨.polynomial 28, [24, 10, 87], ⟨25, true, (14183/40000)⟩⟩, ⟨.polynomial 33, [52, 24, 82], ⟨123, true, (412493/1000000)⟩⟩, ⟨.polynomial 34, [11, 87, 52], ⟨247, true, (199383/500000)⟩⟩, ⟨.polynomial 35, [90, 88, 8], ⟨257, true, (165469/500000)⟩⟩, ⟨.polynomial 79, [91, 67, 25], ⟨569, false, (97373/200000)⟩⟩]
def state78 : List Endpoint := [⟨569, false, (97373/200000)⟩, ⟨257, true, (165469/500000)⟩, ⟨247, true, (199383/500000)⟩, ⟨123, true, (412493/1000000)⟩, ⟨25, true, (14183/40000)⟩, ⟨24, true, (81091/250000)⟩, ⟨178, true, (126001/1000000)⟩, ⟨234, true, (63003/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 36, [68, 16, 47], ⟨257, false, (93161/200000)⟩⟩, ⟨.polynomial 67, [91, 28, 55], ⟨278, true, (362287/1000000)⟩⟩, ⟨.polynomial 37, [20, 86, 85], ⟨145, true, (175403/500000)⟩⟩, ⟨.polynomial 39, [86, 24, 9], ⟨158, true, (409849/1000000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (324597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [84, 19, 103, 34, 44, 98, 2], ⟨156, true, (77989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 15, 21, 105, 46, 93, 91], ⟨468, true, (36917/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 20, 102, 53, 109, 10, 101], ⟨236, true, (132459/1000000)⟩⟩]
def state79 : List Endpoint := [⟨236, true, (132459/1000000)⟩, ⟨468, true, (36917/250000)⟩, ⟨156, true, (77989/200000)⟩, ⟨134, false, (324597/500000)⟩, ⟨158, true, (409849/1000000)⟩, ⟨145, true, (175403/500000)⟩, ⟨278, true, (362287/1000000)⟩, ⟨257, false, (93161/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨236, true, (132459/1000000)⟩, ⟨468, true, (36917/250000)⟩, ⟨156, true, (77989/200000)⟩, ⟨134, false, (324597/500000)⟩, ⟨158, true, (409849/1000000)⟩, ⟨145, true, (175403/500000)⟩, ⟨278, true, (362287/1000000)⟩, ⟨257, false, (93161/200000)⟩, ⟨569, false, (97373/200000)⟩, ⟨257, true, (165469/500000)⟩, ⟨247, true, (199383/500000)⟩, ⟨123, true, (412493/1000000)⟩, ⟨25, true, (14183/40000)⟩, ⟨24, true, (81091/250000)⟩, ⟨178, true, (126001/1000000)⟩, ⟨234, true, (63003/500000)⟩, ⟨369, true, (14941/125000)⟩, ⟨567, true, (72469/500000)⟩, ⟨258, true, (129209/500000)⟩, ⟨135, true, (266363/500000)⟩, ⟨246, true, (125771/1000000)⟩, ⟨56, true, (77991/500000)⟩, ⟨129, true, (115583/1000000)⟩, ⟨457, true, (82403/500000)⟩, ⟨358, true, (99127/1000000)⟩, ⟨138, true, (120041/1000000)⟩, ⟨269, true, (43281/250000)⟩, ⟨126, true, (46759/250000)⟩, ⟨15, true, (85203/250000)⟩, ⟨127, true, (242801/1000000)⟩, ⟨17, true, (38703/250000)⟩, ⟨27, true, (174437/1000000)⟩, ⟨378, true, (105419/1000000)⟩, ⟨347, true, (248067/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 32, 33, 34, 36, 47, 49, 50, 51, 56, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [41, 54, 27, 0, 10, 33, 52], ⟨467, true, (18003/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [42, 55, 28, 1, 7, 33, 15], ⟨678, true, (29149/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [40, 4, 29, 62, 17, 59, 58], ⟨346, true, (159607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [41, 5, 30, 63, 65, 27, 28], ⟨368, true, (4869/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,3, true⟩, [42, 55, 33, 13, 46, 45], ⟨237, false, (632359/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [43, 56, 34, 14, 43], ⟨127, false, (411717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [44, 57, 35, 15, 17, 42], ⟨137, false, (96483/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [45, 58, 36, 16, 25, 11], ⟨578, true, (47767/250000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (47767/250000)⟩, ⟨137, false, (96483/250000)⟩, ⟨127, false, (411717/1000000)⟩, ⟨237, false, (632359/1000000)⟩, ⟨368, true, (4869/50000)⟩, ⟨346, true, (159607/1000000)⟩, ⟨678, true, (29149/200000)⟩, ⟨467, true, (18003/100000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [46, 59, 37, 17, 67, 58], ⟨579, true, (22813/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [16, 26, 67, 69, 21, 40], ⟨26, true, (105619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [17, 27, 68, 70, 56, 75], ⟨56, false, (39591/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [18, 28, 69, 71, 80, 39, 41], ⟨16, true, (154817/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [19, 29, 70, 72, 30, 18], ⟨268, true, (61963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 64, 65, 36, 26, 25, 82], ⟨27, true, (174487/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [22, 62, 5, 31, 42, 2, 78], ⟨17, true, (154819/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [23, 63, 6, 32, 76, 42, 37], ⟨127, true, (242811/1000000)⟩⟩]
def state81 : List Endpoint := [⟨127, true, (242811/1000000)⟩, ⟨17, true, (154819/1000000)⟩, ⟨27, true, (174487/1000000)⟩, ⟨268, true, (61963/500000)⟩, ⟨16, true, (154817/1000000)⟩, ⟨56, false, (39591/100000)⟩, ⟨26, true, (105619/1000000)⟩, ⟨579, true, (22813/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [24, 64, 7, 33, 75, 42], ⟨279, true, (86563/500000)⟩⟩, ⟨.polynomial 57, [7, 38, 77], ⟨25, true, (354601/1000000)⟩⟩, ⟨.polynomial 80, [85, 84, 15], ⟨34, true, (345607/1000000)⟩⟩, ⟨.polynomial 42, [85, 82, 20], ⟨48, true, (83417/250000)⟩⟩, ⟨.polynomial 43, [85, 5, 71], ⟨15, true, (340819/1000000)⟩⟩, ⟨.polynomial 46, [21, 48, 75], ⟨123, true, (82499/200000)⟩⟩, ⟨.polynomial 75, [22, 48, 38], ⟨239, true, (425111/1000000)⟩⟩, ⟨.polynomial 47, [43, 81, 22], ⟨247, true, (398801/1000000)⟩⟩]
def state82 : List Endpoint := [⟨247, true, (398801/1000000)⟩, ⟨239, true, (425111/1000000)⟩, ⟨123, true, (82499/200000)⟩, ⟨15, true, (340819/1000000)⟩, ⟨48, true, (83417/250000)⟩, ⟨34, true, (345607/1000000)⟩, ⟨25, true, (354601/1000000)⟩, ⟨279, true, (86563/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 2, [61, 7, 15], ⟨257, false, (232899/500000)⟩⟩, ⟨.polynomial 49, [83, 12, 23], ⟨278, true, (362671/1000000)⟩⟩, ⟨.polynomial 51, [77, 18, 40], ⟨158, true, (410069/1000000)⟩⟩, ⟨.polynomial 3, [9, 49, 96, 86, 65], ⟨29, true, (126281/1000000)⟩⟩, ⟨.polynomial 59, [10, 86, 14, 88, 3], ⟨26, true, (26409/250000)⟩⟩, ⟨.polynomial 4, [90, 87, 89, 13, 4], ⟨126, true, (187041/1000000)⟩⟩, ⟨.polynomial 5, [90, 13, 89, 88, 5], ⟨269, true, (21641/125000)⟩⟩, ⟨.polynomial 78, [9, 55, 93, 50, 73], ⟨138, true, (60049/500000)⟩⟩]
def state83 : List Endpoint := [⟨138, true, (60049/500000)⟩, ⟨269, true, (21641/125000)⟩, ⟨126, true, (187041/1000000)⟩, ⟨26, true, (26409/250000)⟩, ⟨29, true, (126281/1000000)⟩, ⟨158, true, (410069/1000000)⟩, ⟨278, true, (362671/1000000)⟩, ⟨257, false, (232899/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨138, true, (60049/500000)⟩, ⟨269, true, (21641/125000)⟩, ⟨126, true, (187041/1000000)⟩, ⟨26, true, (26409/250000)⟩, ⟨29, true, (126281/1000000)⟩, ⟨158, true, (410069/1000000)⟩, ⟨278, true, (362671/1000000)⟩, ⟨247, true, (398801/1000000)⟩, ⟨239, true, (425111/1000000)⟩, ⟨123, true, (82499/200000)⟩, ⟨15, true, (340819/1000000)⟩, ⟨48, true, (83417/250000)⟩, ⟨34, true, (345607/1000000)⟩, ⟨25, true, (354601/1000000)⟩, ⟨127, true, (242811/1000000)⟩, ⟨17, true, (154819/1000000)⟩, ⟨16, true, (154817/1000000)⟩, ⟨56, false, (39591/100000)⟩, ⟨579, true, (22813/200000)⟩, ⟨137, false, (96483/250000)⟩, ⟨127, false, (411717/1000000)⟩, ⟨237, false, (632359/1000000)⟩, ⟨368, true, (4869/50000)⟩, ⟨346, true, (159607/1000000)⟩, ⟨236, true, (132459/1000000)⟩, ⟨134, false, (324597/500000)⟩, ⟨145, true, (175403/500000)⟩, ⟨569, false, (97373/200000)⟩, ⟨257, true, (165469/500000)⟩, ⟨234, true, (63003/500000)⟩, ⟨258, true, (129209/500000)⟩, ⟨135, true, (266363/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 25, 26, 27, 28, 29, 32, 35, 37, 40, 41, 47, 50, 51, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 71, [56, 48, 30, 26, 32], ⟨245, true, (93907/500000)⟩⟩, ⟨.polynomial 64, [10, 48, 15, 52, 38], ⟨137, true, (164943/1000000)⟩⟩, ⟨.polynomial 12, [9, 48, 30, 49, 22], ⟨457, true, (32967/200000)⟩⟩, ⟨.polynomial 14, [7, 48, 62, 57, 43], ⟨129, true, (57793/500000)⟩⟩, ⟨.polynomial 15, [58, 47, 5, 22, 31], ⟨279, true, (173127/1000000)⟩⟩, ⟨.polynomial 65, [57, 21, 31, 67, 36, 66, 30], ⟨56, true, (156023/1000000)⟩⟩, ⟨.polynomial 76, [32, 64, 11, 67, 54, 22, 23], ⟨148, true, (215097/1000000)⟩⟩, ⟨.polynomial 20, [59, 9, 33, 31, 58, 62, 40], ⟨246, true, (62891/500000)⟩⟩]
def state84 : List Endpoint := [⟨246, true, (62891/500000)⟩, ⟨148, true, (215097/1000000)⟩, ⟨56, true, (156023/1000000)⟩, ⟨279, true, (173127/1000000)⟩, ⟨129, true, (57793/500000)⟩, ⟨457, true, (32967/200000)⟩, ⟨137, true, (164943/1000000)⟩, ⟨245, true, (93907/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 53, [57, 14, 30, 22, 8, 61, 29], ⟨168, true, (108391/1000000)⟩⟩, ⟨.polynomial 77, [61, 5, 35, 17, 60, 63, 45], ⟨135, true, (21311/40000)⟩⟩, ⟨.polynomial 24, [65, 8, 63, 0, 38, 59, 48], ⟨567, true, (144949/1000000)⟩⟩, ⟨.polynomial 55, [10, 60, 37, 35, 67, 34, 48], ⟨356, true, (99659/500000)⟩⟩, ⟨.polynomial 72, [57, 36, 8, 0, 66, 61, 47], ⟨369, true, (23909/200000)⟩⟩, ⟨.polynomial 81, [42, 59, 64, 41, 22, 10, 50], ⟨357, true, (2561/10000)⟩⟩, ⟨.polynomial 82, [26, 60, 66, 29, 77, 61, 33], ⟨45, true, (52093/200000)⟩⟩, ⟨.polynomial 83, [28, 59, 25, 10, 79, 33, 50], ⟨79, true, (122767/1000000)⟩⟩]
def state85 : List Endpoint := [⟨79, true, (122767/1000000)⟩, ⟨45, true, (52093/200000)⟩, ⟨357, true, (2561/10000)⟩, ⟨369, true, (23909/200000)⟩, ⟨356, true, (99659/500000)⟩, ⟨567, true, (144949/1000000)⟩, ⟨135, true, (21311/40000)⟩, ⟨168, true, (108391/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨79, true, (122767/1000000)⟩, ⟨45, true, (52093/200000)⟩, ⟨357, true, (2561/10000)⟩, ⟨369, true, (23909/200000)⟩, ⟨356, true, (99659/500000)⟩, ⟨567, true, (144949/1000000)⟩, ⟨168, true, (108391/1000000)⟩, ⟨246, true, (62891/500000)⟩, ⟨148, true, (215097/1000000)⟩, ⟨56, true, (156023/1000000)⟩, ⟨279, true, (173127/1000000)⟩, ⟨457, true, (32967/200000)⟩, ⟨269, true, (21641/125000)⟩, ⟨126, true, (187041/1000000)⟩, ⟨26, true, (26409/250000)⟩, ⟨15, true, (340819/1000000)⟩, ⟨48, true, (83417/250000)⟩, ⟨127, true, (242811/1000000)⟩, ⟨16, true, (154817/1000000)⟩, ⟨579, true, (22813/200000)⟩, ⟨236, true, (132459/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 17, 18, 19, 26, 27, 30, 32, 34, 40, 49, 50, 51, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 84, [42, 0, 19], ⟨59, true, (41229/125000)⟩⟩, ⟨.polynomial 33, [21, 14, 34], ⟨123, true, (33/80)⟩⟩, ⟨.polynomial 85, [22, 14, 5], ⟨239, true, (106283/250000)⟩⟩, ⟨.polynomial 35, [40, 38, 8], ⟨257, true, (330949/1000000)⟩⟩, ⟨.polynomial 79, [41, 26, 16], ⟨569, false, (486861/1000000)⟩⟩, ⟨.polynomial 37, [16, 36, 35], ⟨145, true, (70167/200000)⟩⟩, ⟨.polynomial 40, [11, 25, 33], ⟨569, true, (176007/500000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (129833/200000)⟩⟩]
def state86 : List Endpoint := [⟨134, false, (129833/200000)⟩, ⟨569, true, (176007/500000)⟩, ⟨145, true, (70167/200000)⟩, ⟨569, false, (486861/1000000)⟩, ⟨257, true, (330949/1000000)⟩, ⟨239, true, (106283/250000)⟩, ⟨123, true, (33/80)⟩, ⟨59, true, (41229/125000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [34, 15, 51, 22, 23, 46, 2], ⟨156, true, (77991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 13, 18, 53, 25, 43, 41], ⟨468, true, (9233/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 16, 50, 28, 56, 8, 49], ⟨236, true, (6623/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [34, 41, 28, 7, 47, 40], ⟨579, true, (57033/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [34, 0, 22, 8, 34], ⟨279, false, (153987/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [8, 40, 1, 18, 49, 25], ⟨279, true, (173129/1000000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (173129/1000000)⟩, ⟨279, false, (153987/500000)⟩, ⟨579, true, (57033/500000)⟩, ⟨236, true, (6623/50000)⟩, ⟨468, true, (9233/62500)⟩, ⟨156, true, (77991/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-83417/250000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-41229/125000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-106283/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-33/80),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((129833/200000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-215097/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((129833/200000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6623/50000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-9233/62500),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-176007/500000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-21641/125000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-57033/500000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-2561/10000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-173129/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((153987/500000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-77991/200000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-330949/1000000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (125462401/100000000)
end CoordinateRelation33
def factor33 : Polynomial := [((220/251),[2, 11]), ((9491062651/25100000000),[0, 2]), ((-9491062651/25100000000),[0, 10]), ((-125462401/100000000),[4, 11]), ((125462401/100000000),[10]), ((-125462401/100000000),[2])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (144504441/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((220/251),[2, 11]), ((-14270614691/25100000000),[5, 10]), ((14270614691/25100000000),[2, 5]), ((-144504441/100000000),[4, 11]), ((144504441/100000000),[10]), ((-144504441/100000000),[2])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (83417/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((83417/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (41229/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((41229/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (106283/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((106283/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (33/80)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((33/80):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨134, false, (129833/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((129833/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (215097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((215097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (70167/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((70167/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (6623/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6623/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (9233/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((9233/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (176007/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((176007/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (21641/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((21641/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (57033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((57033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (2561/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((2561/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (173129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((173129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, false, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,7,9)) ≤ (((153987/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (77991/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((77991/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (330949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((330949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (5103/10000) (125462401/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (5103/10000) (52093/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (52093/200000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (5923/10000) (144504441/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (5923/10000) (70167/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (70167/200000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((1327/10000),(80881/250000)), ((16597/125000),(98309/500000)), ((163501/200000),(206453/250000)), ((158277/250000),(657411/1000000)), ((163501/200000),(206453/250000)), ((642303/1000000),(833127/1000000)), ((296633/1000000),(67849/125000)), ((43301/200000),(244273/500000)), ((148317/500000),(237127/500000)), ((606219/1000000),(212129/250000)), ((108801/125000),1), ((8387/62500),(4619/31250)), ((16597/125000),(36499/200000)), ((874659/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(40587/100000)), ((59413/100000),(220/251)), ((45159/100000),(220/251)), ((529671/1000000),(220/251)), ((547817/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((702049/1000000),1), ((31/251),(542827/1000000)), ((31/251),(250093/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(45159/100000)⟩, ⟨0,11,false,(542827/1000000)⟩, ⟨1,12,false,(250093/500000)⟩, ⟨2,1,false,(451363/1000000)⟩, ⟨2,2,true,(548637/1000000)⟩, ⟨3,1,false,(40587/100000)⟩, ⟨3,2,true,(59413/100000)⟩, ⟨3,5,true,(547817/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(40587/100000)), ((59413/100000),(220/251)), ((45159/100000),(657411/1000000)), ((163501/200000),(220/251)), ((612229/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((30297/40000),1), ((31/251),(20333/40000)), ((31/251),(36499/200000)), ((874659/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(163501/200000)⟩, ⟨4,12,false,(36499/200000)⟩, ⟨4,13,true,(874659/1000000)⟩, ⟨5,5,true,(612229/1000000)⟩, ⟨6,10,true,(30297/40000)⟩, ⟨7,3,false,(337199/500000)⟩, ⟨8,11,false,(20333/40000)⟩, ⟨9,3,false,(657411/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(40587/100000)), ((59413/100000),(220/251)), ((45159/100000),(657411/1000000)), ((163501/200000),(220/251)), ((612229/1000000),(220/251)), ((296633/1000000),(297239/500000)), ((21989/125000),(532511/1000000)), ((212703/1000000),(124079/200000)), ((69323/125000),(212129/250000)), ((30297/40000),1), ((31/251),(463929/1000000)), ((31/251),(36499/200000)), ((874659/1000000),1)]
def cutGroup2 : List Cut := [⟨10,7,true,(21989/125000)⟩, ⟨11,11,false,(463929/1000000)⟩, ⟨12,7,false,(532511/1000000)⟩, ⟨13,6,false,(297239/500000)⟩, ⟨14,6,true,(296633/1000000)⟩, ⟨15,9,false,(212129/250000)⟩, ⟨16,8,true,(212703/1000000)⟩, ⟨17,8,false,(124079/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(470329/1000000)), ((31/251),(40587/100000)), ((59413/100000),(220/251)), ((45159/100000),(657411/1000000)), ((163501/200000),(220/251)), ((612229/1000000),(220/251)), ((296633/1000000),(67849/125000)), ((43301/200000),(244273/500000)), ((148317/500000),(237127/500000)), ((606219/1000000),(212129/250000)), ((30297/40000),1), ((31/251),(463929/1000000)), ((31/251),(36499/200000)), ((874659/1000000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(148317/500000)⟩, ⟨19,8,false,(123269/200000)⟩, ⟨20,7,false,(515359/1000000)⟩, ⟨21,9,true,(606219/1000000)⟩, ⟨22,7,false,(244273/500000)⟩, ⟨23,7,true,(43301/200000)⟩, ⟨24,6,false,(67849/125000)⟩, ⟨25,8,false,(237127/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(357977/1000000)), ((31/251),(40587/100000)), ((163501/200000),(206453/250000)), ((158277/250000),(657411/1000000)), ((163501/200000),(206453/250000)), ((158277/250000),(43379/50000)), ((296633/1000000),(67849/125000)), ((43301/200000),(244273/500000)), ((148317/500000),(237127/500000)), ((606219/1000000),(212129/250000)), ((30297/40000),1), ((31/251),(4619/31250)), ((31/251),(36499/200000)), ((874659/1000000),1)]
def cutGroup4 : List Cut := [⟨26,2,true,(163501/200000)⟩, ⟨27,2,false,(206453/250000)⟩, ⟨27,3,true,(158277/250000)⟩, ⟨27,11,false,(4619/31250)⟩, ⟨28,4,false,(206453/250000)⟩, ⟨29,5,false,(43379/50000)⟩, ⟨30,0,false,(357977/1000000)⟩, ⟨30,5,true,(158277/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1327/10000),(80881/250000)), ((16597/125000),(40587/100000)), ((163501/200000),(206453/250000)), ((158277/250000),(657411/1000000)), ((163501/200000),(206453/250000)), ((158277/250000),(833127/1000000)), ((296633/1000000),(67849/125000)), ((43301/200000),(244273/500000)), ((148317/500000),(237127/500000)), ((606219/1000000),(212129/250000)), ((108801/125000),1), ((31/251),(4619/31250)), ((124987/1000000),(36499/200000)), ((874659/1000000),1)]
def cutGroup5 : List Cut := [⟨30,12,true,(124987/1000000)⟩, ⟨31,1,true,(124987/1000000)⟩, ⟨32,5,false,(833127/1000000)⟩, ⟨33,10,true,(849111/1000000)⟩, ⟨34,10,true,(108801/125000)⟩, ⟨35,0,true,(1327/10000)⟩, ⟨36,1,true,(16597/125000)⟩, ⟨37,0,false,(80881/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨37,5,true,(642303/1000000)⟩, ⟨37,12,true,(16597/125000)⟩, ⟨38,1,false,(98309/500000)⟩, ⟨38,11,true,(8387/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor4.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor4 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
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
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_false p hbox hs hstate87


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpp
