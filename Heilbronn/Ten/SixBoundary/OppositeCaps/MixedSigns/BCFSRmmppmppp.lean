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

/-! The scalar contradiction of the BC/FS route Rmmppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨459, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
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
    cap_seed hs (4,5,9) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1298235891/2761000000))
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
    cap_seed hs (0,2,8) true (5805562498763/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5805562498763/11000000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [[(-1,[256, 279]), (1,[257, 269]), (-1,[259, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(-1,[257, 178]), (1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (-1,[269, 579]), (1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 2 5 6 9
def clause : Clause := [[(-1,[256, 19]), (-1,[569, 12]), (-1,[269, 15]), (1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 2 5 7 9
def clause : Clause := [[(-1,[257, 19]), (-1,[579, 12]), (-1,[279, 15]), (1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [[(1,[35, 128]), (-1,[358, 12]), (-1,[58, 123]), (-1,[38, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(1,[56, 128]), (-1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,0,5,6,7⟩
def clause : Clause := [[(-1,[25, 267]), (1,[26, 257]), (-1,[27, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,5,6,7,8⟩
def clause : Clause := [[(-1,[256, 278]), (1,[257, 268]), (-1,[258, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(1,[125, 578]), (-1,[257, 158]), (-1,[258, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(1,[246, 567]), (-1,[256, 467]), (-1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 2 5 1 9
def clause : Clause := [[(1,[125, 689]), (-1,[159, 268]), (-1,[129, 568]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (6,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [[(-1,[235, 267]), (1,[236, 257]), (-1,[237, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(1,[124, 178]), (-1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 7 3 5 1 8
def clause : Clause := [[(1,[135, 78]), (-1,[158, 37]), (-1,[138, 57]), (-1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [[(-1,[256, 78]), (1,[567, 28]), (-1,[267, 58]), (-1,[257, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 5 1 6 8 9
def clause : Clause := [[(-1,[168, 259]), (1,[689, 125]), (-1,[189, 256]), (-1,[169, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (1,[127, 579]), (-1,[279, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 7 2 5 6 9
def clause : Clause := [[(-1,[256, 179]), (1,[569, 127]), (-1,[269, 157]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 7 8 0 2 5 1
def clause : Clause := [[(-1,[25, 178]), (1,[125, 78]), (-1,[15, 278]), (-1,[12, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (-1,[169, 235]), (1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 2 3 4 5
def clause : Clause := [[(-1,[234, 156]), (-1,[345, 126]), (-1,[245, 136]), (1,[235, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (5,4,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (1,[126, 567]), (-1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C83.terms (by simpa [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,3,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C114.terms (by
      have h := p.upper_area.2
      norm_num [C114.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 48, 31], ⟨127, false, (92731/200000)⟩⟩, ⟨.polynomial 1, [10, 50, 43], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [11, 42, 28], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [70, 61, 68, 63, 19], ⟨56, true, (61889/500000)⟩⟩, ⟨.polynomial 4, [75, 49, 74, 51, 14], ⟨29, true, (21657/200000)⟩⟩, ⟨.polynomial 5, [55, 49, 54, 51, 2], ⟨126, true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [55, 46, 53, 50, 3], ⟨269, true, (129087/1000000)⟩⟩, ⟨.polynomial 7, [74, 44, 71, 46, 26], ⟨358, true, (1583/15625)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (1583/15625)⟩, ⟨269, true, (129087/1000000)⟩, ⟨126, true, (129087/1000000)⟩, ⟨29, true, (21657/200000)⟩, ⟨56, true, (61889/500000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨127, false, (92731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 43, 73, 46, 25], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 9, [75, 1, 73, 45, 27], ⟨138, true, (4017/20000)⟩⟩, ⟨.polynomial 10, [67, 47, 65, 48, 13], ⟨234, true, (1207/12500)⟩⟩, ⟨.polynomial 11, [49, 44, 48, 45, 18], ⟨148, true, (7083/50000)⟩⟩, ⟨.polynomial 12, [60, 41, 59, 43, 22], ⟨579, true, (21657/200000)⟩⟩, ⟨.polynomial 13, [79, 47, 75, 51, 18], ⟨14, true, (45609/200000)⟩⟩, ⟨.polynomial 14, [67, 45, 64, 46, 16], ⟨127, true, (192787/1000000)⟩⟩, ⟨.polynomial 15, [53, 46, 51, 47, 17], ⟨137, true, (39967/250000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (39967/250000)⟩, ⟨127, true, (192787/1000000)⟩, ⟨14, true, (45609/200000)⟩, ⟨579, true, (21657/200000)⟩, ⟨148, true, (7083/50000)⟩, ⟨234, true, (1207/12500)⟩, ⟨138, true, (4017/20000)⟩, ⟨346, true, (101499/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 47, 64, 48, 15], ⟨457, true, (111923/1000000)⟩⟩, ⟨.polynomial 17, [65, 42, 58, 48, 16], ⟨578, true, (111923/1000000)⟩⟩, ⟨.polynomial 18, [13, 47, 77, 65, 32], ⟨129, true, (113051/1000000)⟩⟩, ⟨.polynomial 19, [66, 42, 12, 6, 17], ⟨279, true, (69243/500000)⟩⟩, ⟨.polynomial 20, [69, 79, 47, 90, 13, 82, 29], ⟨16, true, (46887/500000)⟩⟩, ⟨.polynomial 21, [69, 80, 8, 91, 1, 83, 30], ⟨17, true, (19829/200000)⟩⟩, ⟨.polynomial 22, [14, 92, 82, 79, 86, 72, 40], ⟨128, true, (301401/1000000)⟩⟩, ⟨.polynomial 23, [62, 17, 57, 79, 61, 72, 28], ⟨246, true, (23551/250000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (23551/250000)⟩, ⟨128, true, (301401/1000000)⟩, ⟨17, true, (19829/200000)⟩, ⟨16, true, (46887/500000)⟩, ⟨279, true, (69243/500000)⟩, ⟨129, true, (113051/1000000)⟩, ⟨578, true, (111923/1000000)⟩, ⟨457, true, (111923/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 61, 54, 13, 1, 63, 30], ⟨258, true, (146843/1000000)⟩⟩, ⟨.polynomial 25, [1, 9, 69, 63, 77, 60, 38], ⟨467, true, (12377/100000)⟩⟩, ⟨.polynomial 26, [75, 10, 70, 62, 74, 61, 39], ⟨567, true, (68239/500000)⟩⟩, ⟨.polynomial 27, [77, 85, 89, 70, 97, 55, 48], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 28, [97, 91, 4], ⟨24, true, (70051/250000)⟩⟩, ⟨.polynomial 29, [98, 25, 78], ⟨25, true, (154889/500000)⟩⟩, ⟨.polynomial 30, [95, 93, 21], ⟨34, true, (287499/1000000)⟩⟩, ⟨.polynomial 31, [92, 9, 62], ⟨15, true, (57029/200000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (57029/200000)⟩, ⟨34, true, (287499/1000000)⟩, ⟨25, true, (154889/500000)⟩, ⟨24, true, (70051/250000)⟩, ⟨168, true, (71839/500000)⟩, ⟨567, true, (68239/500000)⟩, ⟨467, true, (12377/100000)⟩, ⟨258, true, (146843/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [43, 79, 33], ⟨245, false, (652699/1000000)⟩⟩, ⟨.polynomial 33, [9, 77, 7], ⟨247, true, (155487/500000)⟩⟩, ⟨.polynomial 34, [83, 78, 7], ⟨257, true, (161239/500000)⟩⟩, ⟨.polynomial 35, [44, 15, 22], ⟨257, false, (253109/500000)⟩⟩, ⟨.polynomial 36, [19, 68, 67], ⟨145, true, (297923/1000000)⟩⟩, ⟨.polynomial 37, [68, 19, 62], ⟨158, true, (297923/1000000)⟩⟩, ⟨.polynomial 38, [11, 25, 61], ⟨569, true, (337763/1000000)⟩⟩, ⟨.polynomial 39, [106, 55], ⟨58, true, (119193/500000)⟩⟩]
def state4 : List Endpoint := [⟨58, true, (119193/500000)⟩, ⟨569, true, (337763/1000000)⟩, ⟨158, true, (297923/1000000)⟩, ⟨145, true, (297923/1000000)⟩, ⟨257, false, (253109/500000)⟩, ⟨257, true, (161239/500000)⟩, ⟨247, true, (155487/500000)⟩, ⟨245, false, (652699/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [3], ⟨134, false, (702077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [62, 90, 37, 110, 105, 96, 33], ⟨368, true, (119189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 85, 100, 111, 28, 95, 30], ⟨146, true, (21513/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [63, 86, 101, 112, 11, 93, 5], ⟨156, true, (359441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [64, 87, 102, 113, 105, 9, 26], ⟨567, true, (13677/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 80, 24, 110, 5, 37, 7], ⟨568, true, (148331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [62, 4, 104, 111, 113, 6], ⟨56, true, (63483/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 78, 25, 108, 16, 86, 85], ⟨347, true, (2982/15625)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (2982/15625)⟩, ⟨56, true, (63483/500000)⟩, ⟨568, true, (148331/1000000)⟩, ⟨567, true, (13677/100000)⟩, ⟨156, true, (359441/1000000)⟩, ⟨146, true, (21513/100000)⟩, ⟨368, true, (119189/1000000)⟩, ⟨134, false, (702077/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨347, true, (2982/15625)⟩, ⟨56, true, (63483/500000)⟩, ⟨568, true, (148331/1000000)⟩, ⟨567, true, (13677/100000)⟩, ⟨156, true, (359441/1000000)⟩, ⟨146, true, (21513/100000)⟩, ⟨368, true, (119189/1000000)⟩, ⟨134, false, (702077/1000000)⟩, ⟨569, true, (337763/1000000)⟩, ⟨158, true, (297923/1000000)⟩, ⟨145, true, (297923/1000000)⟩, ⟨257, false, (253109/500000)⟩, ⟨257, true, (161239/500000)⟩, ⟨247, true, (155487/500000)⟩, ⟨245, false, (652699/1000000)⟩, ⟨15, true, (57029/200000)⟩, ⟨25, true, (154889/500000)⟩, ⟨24, true, (70051/250000)⟩, ⟨168, true, (71839/500000)⟩, ⟨258, true, (146843/1000000)⟩, ⟨246, true, (23551/250000)⟩, ⟨17, true, (19829/200000)⟩, ⟨279, true, (69243/500000)⟩, ⟨129, true, (113051/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨127, true, (192787/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨234, true, (1207/12500)⟩, ⟨138, true, (4017/20000)⟩, ⟨358, true, (1583/15625)⟩, ⟨126, true, (129087/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 26, 28, 29, 32, 33, 36, 37, 38, 40, 42, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 79, 80, 81, 83, 84, 85, 86, 87, 89, 91, 92, 95, 97, 98, 99, 102, 103, 104, 106, 107, 109, 112, 113, 115, 117, 118] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [44, 56, 21, 76, 77, 29, 28], ⟨378, true, (17547/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 60, 31, 74, 14, 1, 58], ⟨467, true, (142853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [44, 61, 32, 75, 66, 1, 56], ⟨678, true, (5139/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [42, 7, 33, 71, 30, 66, 65], ⟨346, true, (4333/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [43, 60, 29, 16, 43], ⟨127, false, (420177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [44, 61, 30, 17, 32, 68, 67], ⟨347, true, (234313/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [45, 62, 31, 18, 77, 16], ⟨457, true, (66629/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [46, 63, 32, 19, 77, 65, 33], ⟨478, true, (111777/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (111777/1000000)⟩, ⟨457, true, (66629/500000)⟩, ⟨347, true, (234313/1000000)⟩, ⟨127, false, (420177/1000000)⟩, ⟨346, true, (4333/31250)⟩, ⟨678, true, (5139/40000)⟩, ⟨467, true, (142853/1000000)⟩, ⟨378, true, (17547/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [47, 64, 33, 20, 27, 17], ⟨578, true, (13131/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [48, 65, 34, 21, 76, 64], ⟨579, true, (113123/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [21, 13, 76, 78, 79, 35], ⟨126, true, (40729/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [22, 14, 77, 79, 78, 33], ⟨269, true, (7647/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,1, true⟩, [50, 20, 0, 80, 93, 27, 87], ⟨16, true, (66013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [51, 21, 1, 81, 51], ⟨569, false, (507049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 70, 71, 7, 31, 30, 95], ⟨27, true, (159781/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [47, 71, 72, 8, 29, 56], ⟨247, false, (694607/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (694607/1000000)⟩, ⟨27, true, (159781/1000000)⟩, ⟨569, false, (507049/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨269, true, (7647/50000)⟩, ⟨126, true, (40729/250000)⟩, ⟨579, true, (113123/1000000)⟩, ⟨578, true, (13131/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 68, 6, 19, 31, 3, 91], ⟨17, true, (34237/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 69, 7, 20, 86, 6, 40], ⟨127, true, (23073/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 70, 8, 21, 85, 6], ⟨279, true, (16141/100000)⟩⟩, ⟨.polynomial 41, [98, 64], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 42, [100, 21, 88], ⟨25, true, (156483/500000)⟩⟩, ⟨.polynomial 43, [99, 8, 80], ⟨13, true, (159013/500000)⟩⟩, ⟨.polynomial 44, [100, 96, 28], ⟨38, true, (305189/1000000)⟩⟩, ⟨.polynomial 45, [99, 6, 79], ⟨15, true, (80737/250000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (80737/250000)⟩, ⟨38, true, (305189/1000000)⟩, ⟨13, true, (159013/500000)⟩, ⟨25, true, (156483/500000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨279, true, (16141/100000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [97, 13, 83], ⟨123, true, (87229/250000)⟩⟩, ⟨.polynomial 47, [45, 91, 23], ⟨247, true, (330057/1000000)⟩⟩, ⟨.polynomial 48, [94, 92, 29], ⟨257, true, (32277/100000)⟩⟩, ⟨.polynomial 2, [65, 8, 17], ⟨257, false, (59807/125000)⟩⟩, ⟨.polynomial 49, [17, 93, 46], ⟨128, true, (199797/500000)⟩⟩, ⟨.polynomial 50, [95, 94, 26], ⟨278, true, (12579/40000)⟩⟩, ⟨.polynomial 51, [23, 87, 86], ⟨145, true, (159629/500000)⟩⟩, ⟨.polynomial 52, [87, 22, 85], ⟨158, true, (31731/100000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (31731/100000)⟩, ⟨145, true, (159629/500000)⟩, ⟨278, true, (12579/40000)⟩, ⟨128, true, (199797/500000)⟩, ⟨257, false, (59807/125000)⟩, ⟨257, true, (32277/100000)⟩, ⟨247, true, (330057/1000000)⟩, ⟨123, true, (87229/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨158, true, (31731/100000)⟩, ⟨145, true, (159629/500000)⟩, ⟨278, true, (12579/40000)⟩, ⟨128, true, (199797/500000)⟩, ⟨257, false, (59807/125000)⟩, ⟨257, true, (32277/100000)⟩, ⟨247, true, (330057/1000000)⟩, ⟨123, true, (87229/250000)⟩, ⟨15, true, (80737/250000)⟩, ⟨38, true, (305189/1000000)⟩, ⟨13, true, (159013/500000)⟩, ⟨25, true, (156483/500000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨279, true, (16141/100000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩, ⟨247, false, (694607/1000000)⟩, ⟨27, true, (159781/1000000)⟩, ⟨569, false, (507049/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨478, true, (111777/1000000)⟩, ⟨347, true, (234313/1000000)⟩, ⟨127, false, (420177/1000000)⟩, ⟨346, true, (4333/31250)⟩, ⟨467, true, (142853/1000000)⟩, ⟨568, true, (148331/1000000)⟩, ⟨156, true, (359441/1000000)⟩, ⟨146, true, (21513/100000)⟩, ⟨134, false, (702077/1000000)⟩, ⟨129, true, (113051/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 30, 34, 36, 37, 39, 55, 56, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [10, 12, 9, 8, 47], ⟨18, true, (201521/1000000)⟩⟩, ⟨.polynomial 4, [12, 30, 80, 67, 40], ⟨29, true, (59787/500000)⟩⟩, ⟨.polynomial 5, [70, 67, 69, 16, 6], ⟨126, true, (5617/31250)⟩⟩, ⟨.polynomial 6, [70, 16, 69, 68, 7], ⟨269, true, (16627/100000)⟩⟩, ⟨.polynomial 7, [81, 65, 13, 67, 52], ⟨358, true, (52613/500000)⟩⟩, ⟨.polynomial 9, [15, 0, 14, 65, 52], ⟨138, true, (222607/1000000)⟩⟩, ⟨.polynomial 10, [13, 67, 77, 68, 39], ⟨234, true, (1656/15625)⟩⟩, ⟨.polynomial 54, [70, 1, 68, 67, 35], ⟨358, true, (54661/500000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (54661/500000)⟩, ⟨234, true, (1656/15625)⟩, ⟨138, true, (222607/1000000)⟩, ⟨358, true, (52613/500000)⟩, ⟨269, true, (16627/100000)⟩, ⟨126, true, (5617/31250)⟩, ⟨29, true, (59787/500000)⟩, ⟨18, true, (201521/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [70, 66, 69, 9, 44], ⟨148, true, (7481/50000)⟩⟩, ⟨.polynomial 55, [86, 10, 17, 72, 44], ⟨45, true, (47687/200000)⟩⟩, ⟨.polynomial 12, [15, 65, 76, 66, 49], ⟨579, true, (28289/250000)⟩⟩, ⟨.polynomial 13, [21, 12, 19, 73, 46], ⟨14, true, (277007/1000000)⟩⟩, ⟨.polynomial 16, [18, 68, 17, 69, 34], ⟨457, true, (144493/1000000)⟩⟩, ⟨.polynomial 17, [18, 67, 15, 69, 35], ⟨578, true, (35261/250000)⟩⟩, ⟨.polynomial 56, [23, 72, 26, 75, 48], ⟨48, true, (13611/125000)⟩⟩, ⟨.polynomial 18, [13, 70, 89, 81, 58], ⟨129, true, (114641/1000000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (114641/1000000)⟩, ⟨48, true, (13611/125000)⟩, ⟨578, true, (35261/250000)⟩, ⟨457, true, (144493/1000000)⟩, ⟨14, true, (277007/1000000)⟩, ⟨579, true, (28289/250000)⟩, ⟨45, true, (47687/200000)⟩, ⟨148, true, (7481/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [82, 68, 12, 5, 34], ⟨279, true, (32879/200000)⟩⟩, ⟨.polynomial 57, [79, 90, 8, 93, 78, 36, 50], ⟨46, true, (96917/1000000)⟩⟩, ⟨.polynomial 58, [81, 17, 19, 27, 78, 3, 46], ⟨58, true, (256379/1000000)⟩⟩, ⟨.polynomial 59, [44, 98, 92, 87, 0, 16, 56], ⟨56, true, (37059/250000)⟩⟩, ⟨.polynomial 23, [83, 17, 21, 92, 82, 87, 55], ⟨246, true, (52807/500000)⟩⟩, ⟨.polynomial 24, [89, 82, 21, 14, 24, 84, 49], ⟨258, true, (1681/8000)⟩⟩, ⟨.polynomial 26, [89, 52, 87, 82, 27, 81, 64], ⟨567, true, (28529/200000)⟩⟩, ⟨.polynomial 60, [93, 82, 24, 95, 91, 46, 64], ⟨356, true, (161099/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (161099/1000000)⟩, ⟨567, true, (28529/200000)⟩, ⟨258, true, (1681/8000)⟩, ⟨246, true, (52807/500000)⟩, ⟨56, true, (37059/250000)⟩, ⟨58, true, (256379/1000000)⟩, ⟨46, true, (96917/1000000)⟩, ⟨279, true, (32879/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [101, 15, 16, 12, 33, 25, 52], ⟨58, true, (294791/1000000)⟩⟩, ⟨.polynomial 62, [102, 82, 33, 46, 35, 12, 60], ⟨47, true, (194961/1000000)⟩⟩, ⟨.polynomial 63, [18, 45, 1, 85, 35, 52, 73], ⟨168, true, (1729/10000)⟩⟩, ⟨.polynomial 28, [105, 9, 6], ⟨24, true, (295531/1000000)⟩⟩, ⟨.polynomial 29, [106, 8, 95], ⟨25, true, (83559/250000)⟩⟩, ⟨.polynomial 64, [101, 26, 88], ⟨123, true, (22859/62500)⟩⟩, ⟨.polynomial 65, [9, 27, 57], ⟨124, true, (62561/125000)⟩⟩, ⟨.polynomial 33, [10, 96, 55], ⟨247, true, (341467/1000000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (341467/1000000)⟩, ⟨124, true, (62561/125000)⟩, ⟨123, true, (22859/62500)⟩, ⟨25, true, (83559/250000)⟩, ⟨24, true, (295531/1000000)⟩, ⟨168, true, (1729/10000)⟩, ⟨47, true, (194961/1000000)⟩, ⟨58, true, (294791/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [99, 97, 9], ⟨257, true, (65729/200000)⟩⟩, ⟨.polynomial 35, [71, 16, 22], ⟨257, false, (237719/500000)⟩⟩, ⟨.polynomial 36, [21, 91, 90], ⟨145, true, (330493/1000000)⟩⟩, ⟨.polynomial 37, [91, 21, 89], ⟨158, true, (81761/250000)⟩⟩, ⟨.polynomial 38, [13, 25, 88], ⟨569, true, (348801/1000000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (669507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 17, 20, 116, 47, 109, 99], ⟨368, true, (62739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 103, 112, 117, 27, 8, 30], ⟨146, true, (233893/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (233893/1000000)⟩, ⟨368, true, (62739/500000)⟩, ⟨134, false, (669507/1000000)⟩, ⟨569, true, (348801/1000000)⟩, ⟨158, true, (81761/250000)⟩, ⟨145, true, (330493/1000000)⟩, ⟨257, false, (237719/500000)⟩, ⟨257, true, (65729/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨146, true, (233893/1000000)⟩, ⟨368, true, (62739/500000)⟩, ⟨134, false, (669507/1000000)⟩, ⟨569, true, (348801/1000000)⟩, ⟨158, true, (81761/250000)⟩, ⟨145, true, (330493/1000000)⟩, ⟨257, false, (237719/500000)⟩, ⟨257, true, (65729/200000)⟩, ⟨247, true, (341467/1000000)⟩, ⟨123, true, (22859/62500)⟩, ⟨25, true, (83559/250000)⟩, ⟨24, true, (295531/1000000)⟩, ⟨168, true, (1729/10000)⟩, ⟨47, true, (194961/1000000)⟩, ⟨58, true, (294791/1000000)⟩, ⟨356, true, (161099/1000000)⟩, ⟨258, true, (1681/8000)⟩, ⟨246, true, (52807/500000)⟩, ⟨56, true, (37059/250000)⟩, ⟨46, true, (96917/1000000)⟩, ⟨279, true, (32879/200000)⟩, ⟨129, true, (114641/1000000)⟩, ⟨48, true, (13611/125000)⟩, ⟨578, true, (35261/250000)⟩, ⟨45, true, (47687/200000)⟩, ⟨148, true, (7481/50000)⟩, ⟨358, true, (54661/500000)⟩, ⟨234, true, (1656/15625)⟩, ⟨138, true, (222607/1000000)⟩, ⟨126, true, (5617/31250)⟩, ⟨278, true, (12579/40000)⟩, ⟨15, true, (80737/250000)⟩, ⟨38, true, (305189/1000000)⟩, ⟨127, true, (23073/100000)⟩, ⟨17, true, (34237/250000)⟩, ⟨247, false, (694607/1000000)⟩, ⟨27, true, (159781/1000000)⟩, ⟨16, true, (66013/500000)⟩, ⟨478, true, (111777/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 37, 42, 48, 49, 54, 55, 56, 57, 59, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 72, 81, 86, 13, 8, 38], ⟨467, true, (41727/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [58, 73, 82, 87, 32, 77, 5], ⟨156, true, (97263/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [59, 74, 83, 88, 85, 9, 25], ⟨567, true, (35747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 70, 40, 87, 27, 74, 8], ⟨456, true, (168867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 71, 41, 88, 26, 73, 29], ⟨468, true, (103217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [60, 72, 42, 89, 19, 31, 9], ⟨568, true, (20767/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [59, 70, 40, 89, 38, 32, 34], ⟨378, true, (30577/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 74, 36, 87, 37, 0, 69], ⟨678, true, (140517/1000000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (140517/1000000)⟩, ⟨378, true, (30577/200000)⟩, ⟨568, true, (20767/125000)⟩, ⟨468, true, (103217/1000000)⟩, ⟨456, true, (168867/1000000)⟩, ⟨567, true, (35747/250000)⟩, ⟨156, true, (97263/250000)⟩, ⟨467, true, (41727/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [56, 6, 37, 83, 35, 79, 78], ⟨346, true, (73319/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [57, 73, 42, 16, 57], ⟨127, false, (41401/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 74, 43, 17, 37, 81, 80], ⟨347, true, (241167/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [59, 75, 44, 18, 20, 55], ⟨137, false, (393539/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [60, 76, 45, 19, 90, 17], ⟨457, true, (29653/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [61, 77, 46, 20, 90, 79, 38], ⟨478, true, (115267/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [62, 78, 47, 21, 30, 18], ⟨578, true, (38001/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [63, 79, 48, 22, 89, 78], ⟨579, true, (11381/100000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (11381/100000)⟩, ⟨578, true, (38001/250000)⟩, ⟨478, true, (115267/1000000)⟩, ⟨457, true, (29653/200000)⟩, ⟨137, false, (393539/1000000)⟩, ⟨347, true, (241167/1000000)⟩, ⟨127, false, (41401/100000)⟩, ⟨346, true, (73319/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [22, 13, 89, 91, 26, 52], ⟨26, true, (48317/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [23, 14, 90, 92, 75, 100], ⟨56, false, (100467/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [24, 15, 91, 93, 105, 49, 52], ⟨16, true, (9161/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [25, 16, 92, 94, 95, 52], ⟨126, true, (36177/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [26, 17, 93, 95, 36, 50], ⟨268, true, (12827/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [27, 18, 94, 96, 95, 41], ⟨269, true, (167909/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [28, 19, 95, 97, 12, 86], ⟨167, false, (233851/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [29, 20, 96, 98, 69, 27, 85], ⟨168, false, (85761/200000)⟩⟩]
def state17 : List Endpoint := [⟨168, false, (85761/200000)⟩, ⟨167, false, (233851/1000000)⟩, ⟨269, true, (167909/1000000)⟩, ⟨268, true, (12827/125000)⟩, ⟨126, true, (36177/200000)⟩, ⟨16, true, (9161/62500)⟩, ⟨56, false, (100467/250000)⟩, ⟨26, true, (48317/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [71, 27, 2, 99, 71], ⟨569, false, (6151/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [66, 89, 90, 12, 36, 35, 112], ⟨27, true, (83179/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [67, 90, 91, 13, 17, 41, 93], ⟨367, true, (28281/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 87, 11, 24, 58, 8, 109], ⟨17, true, (148849/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 88, 12, 25, 104, 8, 49], ⟨127, true, (239457/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 89, 13, 26, 103, 7], ⟨279, true, (42499/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [5, 90, 14, 27, 5], ⟨567, false, (28527/100000)⟩⟩, ⟨.polynomial 42, [14, 49, 106], ⟨25, true, (33787/100000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (33787/100000)⟩, ⟨567, false, (28527/100000)⟩, ⟨279, true, (42499/250000)⟩, ⟨127, true, (239457/1000000)⟩, ⟨17, true, (148849/1000000)⟩, ⟨367, true, (28281/250000)⟩, ⟨27, true, (83179/500000)⟩, ⟨569, false, (6151/12500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨25, true, (33787/100000)⟩, ⟨567, false, (28527/100000)⟩, ⟨279, true, (42499/250000)⟩, ⟨127, true, (239457/1000000)⟩, ⟨17, true, (148849/1000000)⟩, ⟨367, true, (28281/250000)⟩, ⟨27, true, (83179/500000)⟩, ⟨569, false, (6151/12500)⟩, ⟨168, false, (85761/200000)⟩, ⟨167, false, (233851/1000000)⟩, ⟨268, true, (12827/125000)⟩, ⟨126, true, (36177/200000)⟩, ⟨16, true, (9161/62500)⟩, ⟨56, false, (100467/250000)⟩, ⟨579, true, (11381/100000)⟩, ⟨578, true, (38001/250000)⟩, ⟨478, true, (115267/1000000)⟩, ⟨457, true, (29653/200000)⟩, ⟨137, false, (393539/1000000)⟩, ⟨347, true, (241167/1000000)⟩, ⟨127, false, (41401/100000)⟩, ⟨346, true, (73319/500000)⟩, ⟨678, true, (140517/1000000)⟩, ⟨568, true, (20767/125000)⟩, ⟨468, true, (103217/1000000)⟩, ⟨456, true, (168867/1000000)⟩, ⟨567, true, (35747/250000)⟩, ⟨156, true, (97263/250000)⟩, ⟨467, true, (41727/250000)⟩, ⟨146, true, (233893/1000000)⟩, ⟨368, true, (62739/500000)⟩, ⟨134, false, (669507/1000000)⟩, ⟨168, true, (1729/10000)⟩, ⟨58, true, (294791/1000000)⟩, ⟨258, true, (1681/8000)⟩, ⟨246, true, (52807/500000)⟩, ⟨46, true, (96917/1000000)⟩, ⟨129, true, (114641/1000000)⟩, ⟨148, true, (7481/50000)⟩, ⟨358, true, (54661/500000)⟩, ⟨247, false, (694607/1000000)⟩, ⟨137, true, (39967/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 44, 46, 48, 49, 51, 53, 57, 58, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 119] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 66, [84, 36, 21], ⟨34, true, (67311/200000)⟩⟩, ⟨.polynomial 43, [85, 13, 70], ⟨13, true, (10393/31250)⟩⟩, ⟨.polynomial 44, [86, 83, 32], ⟨38, true, (155739/500000)⟩⟩, ⟨.polynomial 45, [86, 7, 69], ⟨15, true, (334849/1000000)⟩⟩, ⟨.polynomial 46, [84, 15, 73], ⟨123, true, (73377/200000)⟩⟩, ⟨.polynomial 67, [85, 79, 10], ⟨237, true, (74781/250000)⟩⟩, ⟨.polynomial 68, [41, 17, 35], ⟨124, true, (65049/125000)⟩⟩, ⟨.polynomial 47, [42, 81, 35], ⟨247, true, (182761/500000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (182761/500000)⟩, ⟨124, true, (65049/125000)⟩, ⟨237, true, (74781/250000)⟩, ⟨123, true, (73377/200000)⟩, ⟨15, true, (334849/1000000)⟩, ⟨38, true, (155739/500000)⟩, ⟨13, true, (10393/31250)⟩, ⟨34, true, (67311/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [84, 82, 34], ⟨257, true, (82247/250000)⟩⟩, ⟨.polynomial 2, [58, 11, 23], ⟨257, false, (469183/1000000)⟩⟩, ⟨.polynomial 49, [21, 20, 42], ⟨128, true, (456401/1000000)⟩⟩, ⟨.polynomial 50, [85, 21, 33], ⟨278, true, (336133/1000000)⟩⟩, ⟨.polynomial 51, [29, 79, 78], ⟨145, true, (66853/200000)⟩⟩, ⟨.polynomial 52, [79, 28, 77], ⟨158, true, (84501/250000)⟩⟩, ⟨.polynomial 4, [14, 51, 100, 89, 64], ⟨29, true, (61793/500000)⟩⟩, ⟨.polynomial 69, [15, 89, 21, 91, 5], ⟨26, true, (49973/500000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (49973/500000)⟩, ⟨29, true, (61793/500000)⟩, ⟨158, true, (84501/250000)⟩, ⟨145, true, (66853/200000)⟩, ⟨278, true, (336133/1000000)⟩, ⟨128, true, (456401/1000000)⟩, ⟨257, false, (469183/1000000)⟩, ⟨257, true, (82247/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [93, 90, 92, 19, 6], ⟨126, true, (92513/500000)⟩⟩, ⟨.polynomial 70, [93, 5, 51, 91, 7], ⟨268, true, (108277/1000000)⟩⟩, ⟨.polynomial 6, [94, 20, 93, 92, 8], ⟨269, true, (85629/500000)⟩⟩, ⟨.polynomial 9, [17, 58, 16, 89, 77], ⟨138, true, (229709/1000000)⟩⟩, ⟨.polynomial 10, [15, 91, 99, 92, 64], ⟨234, true, (21681/200000)⟩⟩, ⟨.polynomial 54, [94, 1, 92, 91, 52], ⟨358, true, (2319/20000)⟩⟩, ⟨.polynomial 71, [1, 60, 15, 93, 53], ⟨248, true, (1508/15625)⟩⟩, ⟨.polynomial 11, [95, 91, 94, 10, 70], ⟨148, true, (152587/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (152587/1000000)⟩, ⟨248, true, (1508/15625)⟩, ⟨358, true, (2319/20000)⟩, ⟨234, true, (21681/200000)⟩, ⟨138, true, (229709/1000000)⟩, ⟨269, true, (85629/500000)⟩, ⟨268, true, (108277/1000000)⟩, ⟨126, true, (92513/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 72, [15, 10, 58, 90, 74], ⟨578, true, (156453/1000000)⟩⟩, ⟨.polynomial 12, [16, 90, 100, 91, 75], ⟨579, true, (14231/125000)⟩⟩, ⟨.polynomial 13, [24, 13, 22, 98, 72], ⟨14, true, (14697/50000)⟩⟩, ⟨.polynomial 73, [20, 90, 64, 94, 47], ⟨149, true, (17831/125000)⟩⟩, ⟨.polynomial 74, [104, 56, 102, 53, 29], ⟨246, true, (13683/125000)⟩⟩, ⟨.polynomial 16, [21, 95, 20, 96, 49], ⟨457, true, (156009/1000000)⟩⟩, ⟨.polynomial 56, [27, 98, 63, 101, 75], ⟨48, true, (119879/1000000)⟩⟩, ⟨.polynomial 18, [16, 96, 113, 106, 85], ⟨129, true, (115207/1000000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (115207/1000000)⟩, ⟨48, true, (119879/1000000)⟩, ⟨457, true, (156009/1000000)⟩, ⟨246, true, (13683/125000)⟩, ⟨149, true, (17831/125000)⟩, ⟨14, true, (14697/50000)⟩, ⟨579, true, (14231/125000)⟩, ⟨578, true, (156453/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [107, 94, 13, 6, 39], ⟨279, true, (170783/1000000)⟩⟩, ⟨.polynomial 57, [105, 114, 9, 117, 104, 45, 77], ⟨46, true, (49639/500000)⟩⟩, ⟨.polynomial 75, [104, 115, 20, 118, 12, 46, 47], ⟨138, true, (243087/1000000)⟩⟩, ⟨.polynomial 59, [58, 121, 116, 112, 68, 18, 83], ⟨56, true, (16029/100000)⟩⟩, ⟨.polynomial 24, [113, 107, 22, 15, 25, 109, 67], ⟨258, true, (58831/250000)⟩⟩, ⟨.polynomial 26, [113, 78, 111, 107, 28, 106, 90], ⟨567, true, (143521/1000000)⟩⟩, ⟨.polynomial 60, [116, 107, 25, 118, 115, 59, 90], ⟨356, true, (169011/1000000)⟩⟩, ⟨.polynomial 61, [124, 15, 17, 12, 36, 26, 70], ⟨58, true, (65427/200000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (65427/200000)⟩, ⟨356, true, (169011/1000000)⟩, ⟨567, true, (143521/1000000)⟩, ⟨258, true, (58831/250000)⟩, ⟨56, true, (16029/100000)⟩, ⟨138, true, (243087/1000000)⟩, ⟨46, true, (49639/500000)⟩, ⟨279, true, (170783/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨58, true, (65427/200000)⟩, ⟨356, true, (169011/1000000)⟩, ⟨567, true, (143521/1000000)⟩, ⟨258, true, (58831/250000)⟩, ⟨56, true, (16029/100000)⟩, ⟨138, true, (243087/1000000)⟩, ⟨46, true, (49639/500000)⟩, ⟨279, true, (170783/1000000)⟩, ⟨129, true, (115207/1000000)⟩, ⟨48, true, (119879/1000000)⟩, ⟨457, true, (156009/1000000)⟩, ⟨246, true, (13683/125000)⟩, ⟨149, true, (17831/125000)⟩, ⟨14, true, (14697/50000)⟩, ⟨579, true, (14231/125000)⟩, ⟨578, true, (156453/1000000)⟩, ⟨148, true, (152587/1000000)⟩, ⟨248, true, (1508/15625)⟩, ⟨358, true, (2319/20000)⟩, ⟨268, true, (108277/1000000)⟩, ⟨126, true, (92513/500000)⟩, ⟨26, true, (49973/500000)⟩, ⟨145, true, (66853/200000)⟩, ⟨237, true, (74781/250000)⟩, ⟨15, true, (334849/1000000)⟩, ⟨38, true, (155739/500000)⟩, ⟨13, true, (10393/31250)⟩, ⟨34, true, (67311/200000)⟩, ⟨127, true, (239457/1000000)⟩, ⟨17, true, (148849/1000000)⟩, ⟨27, true, (83179/500000)⟩, ⟨168, false, (85761/200000)⟩, ⟨167, false, (233851/1000000)⟩, ⟨16, true, (9161/62500)⟩, ⟨478, true, (115267/1000000)⟩, ⟨137, false, (393539/1000000)⟩, ⟨347, true, (241167/1000000)⟩, ⟨346, true, (73319/500000)⟩, ⟨678, true, (140517/1000000)⟩, ⟨568, true, (20767/125000)⟩, ⟨468, true, (103217/1000000)⟩, ⟨156, true, (97263/250000)⟩, ⟨467, true, (41727/250000)⟩, ⟨146, true, (233893/1000000)⟩, ⟨368, true, (62739/500000)⟩, ⟨134, false, (669507/1000000)⟩, ⟨247, false, (694607/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 27, 34, 36, 37, 38, 39, 43, 44, 46, 48, 49, 52, 56, 58, 59, 61, 62, 63, 64, 67, 68, 69, 70, 71, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [88, 71, 24, 36, 26, 10, 51], ⟨47, true, (207529/1000000)⟩⟩, ⟨.polynomial 63, [19, 34, 1, 74, 26, 42, 63], ⟨168, true, (192357/1000000)⟩⟩, ⟨.polynomial 76, [77, 22, 19, 75, 84, 45, 33], ⟨234, true, (111787/1000000)⟩⟩, ⟨.polynomial 77, [21, 23, 6, 76, 85, 44, 34], ⟨235, true, (185447/1000000)⟩⟩, ⟨.polynomial 78, [31, 74, 81, 33, 92, 75, 39], ⟨45, true, (251417/1000000)⟩⟩, ⟨.polynomial 79, [74, 24, 13, 44, 84, 3, 60], ⟨689, true, (12169/62500)⟩⟩, ⟨.polynomial 80, [83, 4, 28, 50, 80, 46, 51], ⟨568, true, (17979/100000)⟩⟩, ⟨.polynomial 28, [28, 13, 18], ⟨24, true, (19293/62500)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (19293/62500)⟩, ⟨568, true, (17979/100000)⟩, ⟨689, true, (12169/62500)⟩, ⟨45, true, (251417/1000000)⟩, ⟨235, true, (185447/1000000)⟩, ⟨234, true, (111787/1000000)⟩, ⟨168, true, (192357/1000000)⟩, ⟨47, true, (207529/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [29, 12, 88], ⟨25, true, (88309/250000)⟩⟩, ⟨.polynomial 30, [96, 15, 46], ⟨34, true, (84729/250000)⟩⟩, ⟨.polynomial 64, [93, 30, 83], ⟨123, true, (185513/500000)⟩⟩, ⟨.polynomial 65, [22, 31, 54], ⟨124, true, (528383/1000000)⟩⟩, ⟨.polynomial 33, [23, 90, 54], ⟨247, true, (92343/250000)⟩⟩, ⟨.polynomial 34, [93, 91, 15], ⟨257, true, (329521/1000000)⟩⟩, ⟨.polynomial 35, [68, 21, 28], ⟨257, false, (234179/500000)⟩⟩, ⟨.polynomial 81, [93, 34, 53], ⟨278, true, (170897/500000)⟩⟩]
def state25 : List Endpoint := [⟨278, true, (170897/500000)⟩, ⟨257, false, (234179/500000)⟩, ⟨257, true, (329521/1000000)⟩, ⟨247, true, (92343/250000)⟩, ⟨124, true, (528383/1000000)⟩, ⟨123, true, (185513/500000)⟩, ⟨34, true, (84729/250000)⟩, ⟨25, true, (88309/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [26, 87, 86], ⟨145, true, (342009/1000000)⟩⟩, ⟨.polynomial 37, [87, 32, 85], ⟨158, true, (342453/1000000)⟩⟩, ⟨.polynomial 38, [20, 32, 84], ⟨569, true, (350369/1000000)⟩⟩, ⟨.polynomial 82, [17, 51], ⟨678, true, (29677/200000)⟩⟩, ⟨.polynomial 83, [44], ⟨13, true, (334849/1000000)⟩⟩, ⟨.polynomial 40, [4], ⟨134, false, (657991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 33, 28, 43, 47, 104, 97], ⟨368, true, (6383/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 42, 107, 44, 36, 11, 39], ⟨146, true, (49561/200000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (49561/200000)⟩, ⟨368, true, (6383/50000)⟩, ⟨134, false, (657991/1000000)⟩, ⟨13, true, (334849/1000000)⟩, ⟨678, true, (29677/200000)⟩, ⟨569, true, (350369/1000000)⟩, ⟨158, true, (342453/1000000)⟩, ⟨145, true, (342009/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 43, 108, 45, 23, 11, 58], ⟨467, true, (178971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [88, 44, 109, 46, 49, 106, 7], ⟨156, true, (15983/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, false⟩, [89, 45, 110, 47, 112, 12, 41], ⟨567, true, (146693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [88, 100, 60, 114, 22, 104, 10], ⟨456, true, (172319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 101, 61, 115, 37, 103, 44], ⟨468, true, (3287/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [88, 99, 58, 115, 54, 47, 34], ⟨378, true, (161417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [76, 5, 108, 41, 38, 42, 97], ⟨169, true, (105369/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [86, 5, 51, 111, 28, 108, 107], ⟨346, true, (150621/1000000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (150621/1000000)⟩, ⟨169, true, (105369/1000000)⟩, ⟨378, true, (161417/1000000)⟩, ⟨468, true, (3287/31250)⟩, ⟨456, true, (172319/1000000)⟩, ⟨567, true, (146693/1000000)⟩, ⟨156, true, (15983/40000)⟩, ⟨467, true, (178971/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨346, true, (150621/1000000)⟩, ⟨169, true, (105369/1000000)⟩, ⟨378, true, (161417/1000000)⟩, ⟨468, true, (3287/31250)⟩, ⟨456, true, (172319/1000000)⟩, ⟨567, true, (146693/1000000)⟩, ⟨156, true, (15983/40000)⟩, ⟨467, true, (178971/1000000)⟩, ⟨146, true, (49561/200000)⟩, ⟨368, true, (6383/50000)⟩, ⟨134, false, (657991/1000000)⟩, ⟨13, true, (334849/1000000)⟩, ⟨678, true, (29677/200000)⟩, ⟨569, true, (350369/1000000)⟩, ⟨158, true, (342453/1000000)⟩, ⟨145, true, (342009/1000000)⟩, ⟨278, true, (170897/500000)⟩, ⟨257, false, (234179/500000)⟩, ⟨257, true, (329521/1000000)⟩, ⟨123, true, (185513/500000)⟩, ⟨34, true, (84729/250000)⟩, ⟨25, true, (88309/250000)⟩, ⟨24, true, (19293/62500)⟩, ⟨568, true, (17979/100000)⟩, ⟨689, true, (12169/62500)⟩, ⟨235, true, (185447/1000000)⟩, ⟨234, true, (111787/1000000)⟩, ⟨168, true, (192357/1000000)⟩, ⟨58, true, (65427/200000)⟩, ⟨356, true, (169011/1000000)⟩, ⟨258, true, (58831/250000)⟩, ⟨56, true, (16029/100000)⟩, ⟨138, true, (243087/1000000)⟩, ⟨46, true, (49639/500000)⟩, ⟨279, true, (170783/1000000)⟩, ⟨129, true, (115207/1000000)⟩, ⟨457, true, (156009/1000000)⟩, ⟨246, true, (13683/125000)⟩, ⟨148, true, (152587/1000000)⟩, ⟨248, true, (1508/15625)⟩, ⟨237, true, (74781/250000)⟩, ⟨15, true, (334849/1000000)⟩, ⟨127, true, (239457/1000000)⟩, ⟨17, true, (148849/1000000)⟩, ⟨27, true, (83179/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 48, 49, 55, 56, 60, 61, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [53, 67, 42, 18, 53], ⟨127, false, (206567/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 68, 43, 19, 27, 75, 74], ⟨347, true, (243549/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [55, 69, 44, 20, 21, 51], ⟨137, false, (392033/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [56, 70, 45, 21, 42, 72, 41], ⟨478, true, (116887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [57, 71, 46, 22, 34, 18], ⟨578, true, (161227/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [58, 72, 47, 23, 81, 71], ⟨579, true, (113907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [23, 11, 81, 83, 27, 50], ⟨26, true, (103173/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [24, 12, 82, 84, 68, 89], ⟨56, false, (397513/1000000)⟩⟩]
def state28 : List Endpoint := [⟨56, false, (397513/1000000)⟩, ⟨26, true, (103173/1000000)⟩, ⟨579, true, (113907/1000000)⟩, ⟨578, true, (161227/1000000)⟩, ⟨478, true, (116887/1000000)⟩, ⟨137, false, (392033/1000000)⟩, ⟨347, true, (243549/1000000)⟩, ⟨127, false, (206567/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [25, 13, 83, 85, 93, 49, 51], ⟨16, true, (9507/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [26, 14, 84, 86, 34, 49], ⟨236, true, (96219/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [27, 15, 85, 87, 88, 52], ⟨126, true, (23169/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [28, 16, 86, 88, 41, 27], ⟨268, true, (28649/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [29, 17, 87, 89, 88, 46], ⟨269, true, (42929/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [30, 18, 88, 90, 68, 28, 81], ⟨146, false, (442033/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [31, 19, 89, 91, 13, 81], ⟨167, false, (230599/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [32, 20, 90, 92, 66, 29, 80], ⟨168, false, (419539/1000000)⟩⟩]
def state29 : List Endpoint := [⟨168, false, (419539/1000000)⟩, ⟨167, false, (230599/1000000)⟩, ⟨146, false, (442033/1000000)⟩, ⟨269, true, (42929/250000)⟩, ⟨268, true, (28649/250000)⟩, ⟨126, true, (23169/125000)⟩, ⟨236, true, (96219/1000000)⟩, ⟨16, true, (9507/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [68, 29, 3, 93, 68], ⟨569, false, (488273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 84, 85, 53, 39, 38, 102], ⟨27, true, (85837/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 85, 86, 54, 38, 102, 29], ⟨37, true, (367727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 86, 87, 55, 19, 48, 89], ⟨367, true, (11509/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 83, 14, 25, 61, 11, 101], ⟨17, true, (76427/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 84, 15, 26, 99, 10, 56], ⟨127, true, (241811/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [5, 85, 16, 27, 98, 9], ⟨279, true, (172243/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [6, 86, 17, 28, 6], ⟨567, false, (140683/500000)⟩⟩]
def state30 : List Endpoint := [⟨567, false, (140683/500000)⟩, ⟨279, true, (172243/1000000)⟩, ⟨127, true, (241811/1000000)⟩, ⟨17, true, (76427/500000)⟩, ⟨367, true, (11509/100000)⟩, ⟨37, true, (367727/1000000)⟩, ⟨27, true, (85837/500000)⟩, ⟨569, false, (488273/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [17, 55, 101], ⟨25, true, (356463/1000000)⟩⟩, ⟨.polynomial 66, [108, 58, 25], ⟨34, true, (342899/1000000)⟩⟩, ⟨.polynomial 43, [109, 17, 96], ⟨13, true, (5283/15625)⟩⟩, ⟨.polynomial 44, [110, 107, 36], ⟨38, true, (15683/50000)⟩⟩, ⟨.polynomial 45, [110, 7, 95], ⟨15, true, (169427/500000)⟩⟩, ⟨.polynomial 67, [19, 104, 9], ⟨237, true, (304309/1000000)⟩⟩, ⟨.polynomial 68, [67, 19, 38], ⟨124, true, (542621/1000000)⟩⟩, ⟨.polynomial 47, [68, 106, 38], ⟨247, true, (76287/200000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (76287/200000)⟩, ⟨124, true, (542621/1000000)⟩, ⟨237, true, (304309/1000000)⟩, ⟨15, true, (169427/500000)⟩, ⟨38, true, (15683/50000)⟩, ⟨13, true, (5283/15625)⟩, ⟨34, true, (342899/1000000)⟩, ⟨25, true, (356463/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [109, 107, 37], ⟨257, true, (332693/1000000)⟩⟩, ⟨.polynomial 2, [85, 10, 27], ⟨257, false, (466839/1000000)⟩⟩, ⟨.polynomial 49, [23, 22, 61], ⟨128, true, (98461/200000)⟩⟩, ⟨.polynomial 50, [110, 23, 47], ⟨278, true, (355981/1000000)⟩⟩, ⟨.polynomial 84, [24, 23, 60], ⟨289, true, (60127/125000)⟩⟩, ⟨.polynomial 52, [104, 32, 102], ⟨158, true, (347227/1000000)⟩⟩, ⟨.polynomial 4, [13, 73, 123, 114, 91], ⟨29, true, (63189/500000)⟩⟩, ⟨.polynomial 69, [14, 114, 21, 116, 5], ⟨26, true, (105211/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (105211/1000000)⟩, ⟨29, true, (63189/500000)⟩, ⟨158, true, (347227/1000000)⟩, ⟨289, true, (60127/125000)⟩, ⟨278, true, (355981/1000000)⟩, ⟨128, true, (98461/200000)⟩, ⟨257, false, (466839/1000000)⟩, ⟨257, true, (332693/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨26, true, (105211/1000000)⟩, ⟨29, true, (63189/500000)⟩, ⟨158, true, (347227/1000000)⟩, ⟨289, true, (60127/125000)⟩, ⟨278, true, (355981/1000000)⟩, ⟨128, true, (98461/200000)⟩, ⟨257, false, (466839/1000000)⟩, ⟨257, true, (332693/1000000)⟩, ⟨247, true, (76287/200000)⟩, ⟨124, true, (542621/1000000)⟩, ⟨237, true, (304309/1000000)⟩, ⟨15, true, (169427/500000)⟩, ⟨38, true, (15683/50000)⟩, ⟨13, true, (5283/15625)⟩, ⟨34, true, (342899/1000000)⟩, ⟨567, false, (140683/500000)⟩, ⟨279, true, (172243/1000000)⟩, ⟨127, true, (241811/1000000)⟩, ⟨17, true, (76427/500000)⟩, ⟨367, true, (11509/100000)⟩, ⟨37, true, (367727/1000000)⟩, ⟨27, true, (85837/500000)⟩, ⟨569, false, (488273/1000000)⟩, ⟨168, false, (419539/1000000)⟩, ⟨167, false, (230599/1000000)⟩, ⟨146, false, (442033/1000000)⟩, ⟨16, true, (9507/62500)⟩, ⟨56, false, (397513/1000000)⟩, ⟨478, true, (116887/1000000)⟩, ⟨137, false, (392033/1000000)⟩, ⟨347, true, (243549/1000000)⟩, ⟨127, false, (206567/500000)⟩, ⟨346, true, (150621/1000000)⟩, ⟨169, true, (105369/1000000)⟩, ⟨378, true, (161417/1000000)⟩, ⟨468, true, (3287/31250)⟩, ⟨456, true, (172319/1000000)⟩, ⟨156, true, (15983/40000)⟩, ⟨467, true, (178971/1000000)⟩, ⟨146, true, (49561/200000)⟩, ⟨368, true, (6383/50000)⟩, ⟨134, false, (657991/1000000)⟩, ⟨678, true, (29677/200000)⟩, ⟨145, true, (342009/1000000)⟩, ⟨568, true, (17979/100000)⟩, ⟨235, true, (185447/1000000)⟩, ⟨234, true, (111787/1000000)⟩, ⟨168, true, (192357/1000000)⟩, ⟨58, true, (65427/200000)⟩, ⟨258, true, (58831/250000)⟩, ⟨138, true, (243087/1000000)⟩, ⟨129, true, (115207/1000000)⟩, ⟨148, true, (152587/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 55, 63, 65, 66, 67, 68, 70, 72, 75, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 85, [45, 82, 10, 84, 6], ⟨236, true, (19513/200000)⟩⟩, ⟨.polynomial 5, [86, 83, 85, 18, 7], ⟨126, true, (23303/125000)⟩⟩, ⟨.polynomial 70, [86, 6, 51, 84, 8], ⟨268, true, (23559/200000)⟩⟩, ⟨.polynomial 6, [87, 19, 86, 85, 9], ⟨269, true, (86283/500000)⟩⟩, ⟨.polynomial 54, [85, 54, 83, 82, 45], ⟨358, true, (120491/1000000)⟩⟩, ⟨.polynomial 71, [51, 57, 14, 84, 46], ⟨248, true, (12827/125000)⟩⟩, ⟨.polynomial 11, [86, 82, 85, 49, 64], ⟨148, true, (154119/1000000)⟩⟩, ⟨.polynomial 86, [92, 83, 56, 50, 60], ⟨245, true, (10969/62500)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (10969/62500)⟩, ⟨148, true, (154119/1000000)⟩, ⟨248, true, (12827/125000)⟩, ⟨358, true, (120491/1000000)⟩, ⟨269, true, (86283/500000)⟩, ⟨268, true, (23559/200000)⟩, ⟨126, true, (23303/125000)⟩, ⟨236, true, (19513/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 72, [15, 10, 57, 82, 69], ⟨578, true, (41107/250000)⟩⟩, ⟨.polynomial 12, [16, 82, 92, 83, 70], ⟨579, true, (5713/50000)⟩⟩, ⟨.polynomial 13, [23, 53, 21, 90, 67], ⟨14, true, (150519/500000)⟩⟩, ⟨.polynomial 87, [28, 4, 16, 86, 74], ⟨178, true, (47377/500000)⟩⟩, ⟨.polynomial 73, [21, 84, 63, 87, 43], ⟨149, true, (74041/500000)⟩⟩, ⟨.polynomial 88, [18, 85, 64, 1, 44], ⟨189, true, (27449/200000)⟩⟩, ⟨.polynomial 89, [94, 47, 91, 1, 39], ⟨139, true, (135423/1000000)⟩⟩, ⟨.polynomial 74, [99, 53, 97, 51, 30], ⟨246, true, (7257/62500)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (7257/62500)⟩, ⟨139, true, (135423/1000000)⟩, ⟨189, true, (27449/200000)⟩, ⟨149, true, (74041/500000)⟩, ⟨178, true, (47377/500000)⟩, ⟨14, true, (150519/500000)⟩, ⟨579, true, (5713/50000)⟩, ⟨578, true, (41107/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [24, 90, 23, 91, 47], ⟨457, true, (40189/250000)⟩⟩, ⟨.polynomial 56, [29, 93, 65, 96, 73], ⟨48, true, (63353/500000)⟩⟩, ⟨.polynomial 18, [19, 91, 106, 101, 82], ⟨129, true, (289/2500)⟩⟩, ⟨.polynomial 19, [102, 90, 15, 9, 41], ⟨279, true, (86283/500000)⟩⟩, ⟨.polynomial 57, [100, 107, 13, 110, 99, 46, 75], ⟨46, true, (10023/100000)⟩⟩, ⟨.polynomial 75, [99, 108, 23, 111, 16, 47, 48], ⟨138, true, (251261/1000000)⟩⟩, ⟨.polynomial 90, [24, 42, 0, 111, 17, 40, 79], ⟨78, true, (193349/1000000)⟩⟩, ⟨.polynomial 91, [107, 0, 105, 71, 30, 110, 91], ⟨567, true, (75169/500000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (75169/500000)⟩, ⟨78, true, (193349/1000000)⟩, ⟨138, true, (251261/1000000)⟩, ⟨46, true, (10023/100000)⟩, ⟨279, true, (86283/500000)⟩, ⟨129, true, (289/2500)⟩, ⟨48, true, (63353/500000)⟩, ⟨457, true, (40189/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 92, [71, 107, 10, 108, 57, 73, 85], ⟨689, true, (25587/125000)⟩⟩, ⟨.polynomial 59, [69, 117, 112, 110, 73, 23, 84], ⟨56, true, (84739/500000)⟩⟩, ⟨.polynomial 93, [101, 29, 54, 7, 19, 6, 88], ⟨178, true, (96797/1000000)⟩⟩, ⟨.polynomial 24, [112, 106, 29, 73, 32, 108, 68], ⟨258, true, (124743/500000)⟩⟩, ⟨.polynomial 60, [20, 105, 71, 27, 113, 60, 91], ⟨356, true, (10997/62500)⟩⟩, ⟨.polynomial 61, [120, 22, 24, 18, 41, 72, 70], ⟨58, true, (171111/500000)⟩⟩, ⟨.polynomial 94, [50, 23, 64, 19, 42, 105, 71], ⟨78, true, (204313/1000000)⟩⟩, ⟨.polynomial 62, [122, 106, 42, 61, 44, 14, 88], ⟨47, true, (212369/1000000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (212369/1000000)⟩, ⟨78, true, (204313/1000000)⟩, ⟨58, true, (171111/500000)⟩, ⟨356, true, (10997/62500)⟩, ⟨258, true, (124743/500000)⟩, ⟨178, true, (96797/1000000)⟩, ⟨56, true, (84739/500000)⟩, ⟨689, true, (25587/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨47, true, (212369/1000000)⟩, ⟨78, true, (204313/1000000)⟩, ⟨58, true, (171111/500000)⟩, ⟨356, true, (10997/62500)⟩, ⟨258, true, (124743/500000)⟩, ⟨178, true, (96797/1000000)⟩, ⟨56, true, (84739/500000)⟩, ⟨689, true, (25587/125000)⟩, ⟨567, true, (75169/500000)⟩, ⟨138, true, (251261/1000000)⟩, ⟨46, true, (10023/100000)⟩, ⟨279, true, (86283/500000)⟩, ⟨129, true, (289/2500)⟩, ⟨48, true, (63353/500000)⟩, ⟨457, true, (40189/250000)⟩, ⟨246, true, (7257/62500)⟩, ⟨139, true, (135423/1000000)⟩, ⟨189, true, (27449/200000)⟩, ⟨14, true, (150519/500000)⟩, ⟨579, true, (5713/50000)⟩, ⟨578, true, (41107/250000)⟩, ⟨148, true, (154119/1000000)⟩, ⟨248, true, (12827/125000)⟩, ⟨358, true, (120491/1000000)⟩, ⟨268, true, (23559/200000)⟩, ⟨126, true, (23303/125000)⟩, ⟨236, true, (19513/200000)⟩, ⟨26, true, (105211/1000000)⟩, ⟨15, true, (169427/500000)⟩, ⟨38, true, (15683/50000)⟩, ⟨34, true, (342899/1000000)⟩, ⟨127, true, (241811/1000000)⟩, ⟨17, true, (76427/500000)⟩, ⟨367, true, (11509/100000)⟩, ⟨27, true, (85837/500000)⟩, ⟨168, false, (419539/1000000)⟩, ⟨167, false, (230599/1000000)⟩, ⟨16, true, (9507/62500)⟩, ⟨478, true, (116887/1000000)⟩, ⟨137, false, (392033/1000000)⟩, ⟨468, true, (3287/31250)⟩, ⟨156, true, (15983/40000)⟩, ⟨467, true, (178971/1000000)⟩, ⟨146, true, (49561/200000)⟩, ⟨368, true, (6383/50000)⟩, ⟨134, false, (657991/1000000)⟩, ⟨678, true, (29677/200000)⟩, ⟨145, true, (342009/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 43, 44, 46, 49, 50, 51, 53, 55, 56, 58, 60, 61, 67, 69, 70, 71, 72, 73, 74, 75, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [23, 37, 2, 71, 29, 41, 61], ⟨168, true, (50053/250000)⟩⟩, ⟨.polynomial 76, [74, 26, 23, 72, 81, 44, 36], ⟨234, true, (119003/1000000)⟩⟩, ⟨.polynomial 77, [25, 27, 6, 73, 82, 43, 37], ⟨235, true, (197419/1000000)⟩⟩, ⟨.polynomial 78, [33, 71, 78, 35, 88, 72, 42], ⟨45, true, (5103/20000)⟩⟩, ⟨.polynomial 80, [79, 3, 51, 48, 76, 44, 49], ⟨568, true, (94303/500000)⟩⟩, ⟨.polynomial 28, [32, 15, 20], ⟨24, true, (321553/1000000)⟩⟩, ⟨.polynomial 29, [33, 12, 84], ⟨25, true, (367689/1000000)⟩⟩, ⟨.polynomial 64, [33, 32, 78], ⟨123, true, (376989/1000000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (376989/1000000)⟩, ⟨25, true, (367689/1000000)⟩, ⟨24, true, (321553/1000000)⟩, ⟨568, true, (94303/500000)⟩, ⟨45, true, (5103/20000)⟩, ⟨235, true, (197419/1000000)⟩, ⟨234, true, (119003/1000000)⟩, ⟨168, true, (50053/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 95, [34, 84, 41], ⟨237, true, (61131/200000)⟩⟩, ⟨.polynomial 65, [24, 34, 52], ⟨124, true, (550341/1000000)⟩⟩, ⟨.polynomial 33, [25, 86, 52], ⟨247, true, (388083/1000000)⟩⟩, ⟨.polynomial 34, [89, 87, 19], ⟨257, true, (168169/500000)⟩⟩, ⟨.polynomial 35, [66, 23, 31], ⟨257, false, (466163/1000000)⟩⟩, ⟨.polynomial 81, [89, 37, 59], ⟨278, true, (17959/50000)⟩⟩, ⟨.polynomial 36, [28, 83, 82], ⟨145, true, (86689/250000)⟩⟩, ⟨.polynomial 37, [83, 35, 20], ⟨158, true, (14169/40000)⟩⟩]
def state38 : List Endpoint := [⟨158, true, (14169/40000)⟩, ⟨145, true, (86689/250000)⟩, ⟨278, true, (17959/50000)⟩, ⟨257, false, (466163/1000000)⟩, ⟨257, true, (168169/500000)⟩, ⟨247, true, (388083/1000000)⟩, ⟨124, true, (550341/1000000)⟩, ⟨237, true, (61131/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [24, 35, 81], ⟨569, true, (178799/500000)⟩⟩, ⟨.polynomial 82, [16, 53], ⟨678, true, (155081/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (163311/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 34, 29, 46, 48, 99, 92], ⟨368, true, (32533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 44, 101, 47, 38, 10, 41], ⟨146, true, (32091/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 45, 102, 48, 21, 10, 59], ⟨467, true, (37197/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [84, 46, 103, 49, 50, 101, 6], ⟨156, true, (202249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 47, 104, 50, 55, 54, 28], ⟨167, true, (134861/1000000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (134861/1000000)⟩, ⟨156, true, (202249/500000)⟩, ⟨467, true, (37197/200000)⟩, ⟨146, true, (32091/125000)⟩, ⟨368, true, (32533/250000)⟩, ⟨134, false, (163311/250000)⟩, ⟨678, true, (155081/1000000)⟩, ⟨569, true, (178799/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 95, 61, 108, 20, 99, 9], ⟨456, true, (86757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 96, 62, 109, 38, 98, 46], ⟨468, true, (106361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [85, 6, 107, 110, 108, 42, 43], ⟨169, true, (107327/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [82, 4, 52, 105, 25, 102, 101], ⟨346, true, (155443/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [83, 96, 59, 16, 83], ⟨127, false, (406317/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [84, 97, 60, 17, 21, 80], ⟨137, false, (384219/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [85, 98, 61, 18, 52, 100, 51], ⟨478, true, (118669/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [86, 99, 62, 19, 35, 15], ⟨578, true, (34067/200000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (34067/200000)⟩, ⟨478, true, (118669/1000000)⟩, ⟨137, false, (384219/1000000)⟩, ⟨127, false, (406317/1000000)⟩, ⟨346, true, (155443/1000000)⟩, ⟨169, true, (107327/1000000)⟩, ⟨468, true, (106361/1000000)⟩, ⟨456, true, (86757/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨578, true, (34067/200000)⟩, ⟨478, true, (118669/1000000)⟩, ⟨137, false, (384219/1000000)⟩, ⟨127, false, (406317/1000000)⟩, ⟨346, true, (155443/1000000)⟩, ⟨169, true, (107327/1000000)⟩, ⟨468, true, (106361/1000000)⟩, ⟨456, true, (86757/500000)⟩, ⟨167, true, (134861/1000000)⟩, ⟨156, true, (202249/500000)⟩, ⟨467, true, (37197/200000)⟩, ⟨146, true, (32091/125000)⟩, ⟨368, true, (32533/250000)⟩, ⟨134, false, (163311/250000)⟩, ⟨678, true, (155081/1000000)⟩, ⟨569, true, (178799/500000)⟩, ⟨158, true, (14169/40000)⟩, ⟨145, true, (86689/250000)⟩, ⟨278, true, (17959/50000)⟩, ⟨257, false, (466163/1000000)⟩, ⟨257, true, (168169/500000)⟩, ⟨237, true, (61131/200000)⟩, ⟨25, true, (367689/1000000)⟩, ⟨24, true, (321553/1000000)⟩, ⟨568, true, (94303/500000)⟩, ⟨235, true, (197419/1000000)⟩, ⟨234, true, (119003/1000000)⟩, ⟨168, true, (50053/250000)⟩, ⟨78, true, (204313/1000000)⟩, ⟨58, true, (171111/500000)⟩, ⟨356, true, (10997/62500)⟩, ⟨258, true, (124743/500000)⟩, ⟨178, true, (96797/1000000)⟩, ⟨56, true, (84739/500000)⟩, ⟨689, true, (25587/125000)⟩, ⟨567, true, (75169/500000)⟩, ⟨138, true, (251261/1000000)⟩, ⟨46, true, (10023/100000)⟩, ⟨279, true, (86283/500000)⟩, ⟨129, true, (289/2500)⟩, ⟨457, true, (40189/250000)⟩, ⟨246, true, (7257/62500)⟩, ⟨148, true, (154119/1000000)⟩, ⟨15, true, (169427/500000)⟩, ⟨127, true, (241811/1000000)⟩, ⟨17, true, (76427/500000)⟩, ⟨27, true, (85837/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 53, 60, 63, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [54, 67, 44, 20, 76, 66], ⟨579, true, (57333/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [20, 36, 76, 78, 23, 47], ⟨26, true, (107603/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [21, 37, 77, 79, 64, 84], ⟨56, false, (79227/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [22, 38, 78, 80, 88, 46, 48], ⟨16, true, (153989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [23, 39, 79, 81, 29, 25], ⟨236, true, (100363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [24, 40, 80, 82, 83, 49], ⟨126, true, (37339/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [25, 41, 81, 83, 37, 24], ⟨268, true, (121429/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [26, 42, 82, 84, 83, 45], ⟨269, true, (2161/12500)⟩⟩]
def state41 : List Endpoint := [⟨269, true, (2161/12500)⟩, ⟨268, true, (121429/1000000)⟩, ⟨126, true, (37339/200000)⟩, ⟨236, true, (100363/1000000)⟩, ⟨16, true, (153989/1000000)⟩, ⟨56, false, (79227/200000)⟩, ⟨26, true, (107603/1000000)⟩, ⟨579, true, (57333/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [27, 43, 83, 85, 64, 25, 76], ⟨146, false, (1372/3125)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [28, 44, 84, 86, 12, 76], ⟨167, false, (225643/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [29, 45, 85, 87, 62, 26, 42], ⟨168, false, (51807/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [64, 26, 3, 88, 64], ⟨569, false, (487109/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 79, 80, 52, 35, 34, 97], ⟨27, true, (17619/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 80, 81, 53, 17, 43, 83], ⟨367, true, (23407/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 78, 13, 49, 57, 10, 95], ⟨17, true, (30859/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 79, 14, 50, 93, 9, 54], ⟨127, true, (48553/200000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (48553/200000)⟩, ⟨17, true, (30859/200000)⟩, ⟨367, true, (23407/200000)⟩, ⟨27, true, (17619/100000)⟩, ⟨569, false, (487109/1000000)⟩, ⟨168, false, (51807/125000)⟩, ⟨167, false, (225643/1000000)⟩, ⟨146, false, (1372/3125)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 80, 15, 51, 92, 8], ⟨279, true, (43299/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [5, 81, 16, 52, 5], ⟨567, false, (279443/1000000)⟩⟩, ⟨.polynomial 42, [16, 51, 95], ⟨25, true, (370081/1000000)⟩⟩, ⟨.polynomial 66, [102, 56, 23], ⟨34, true, (348673/1000000)⟩⟩, ⟨.polynomial 43, [103, 16, 90], ⟨13, true, (339989/1000000)⟩⟩, ⟨.polynomial 44, [104, 101, 33], ⟨38, true, (79033/250000)⟩⟩, ⟨.polynomial 45, [104, 7, 89], ⟨15, true, (68059/200000)⟩⟩, ⟨.polynomial 67, [18, 98, 9], ⟨237, true, (155199/500000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (155199/500000)⟩, ⟨15, true, (68059/200000)⟩, ⟨38, true, (79033/250000)⟩, ⟨13, true, (339989/1000000)⟩, ⟨34, true, (348673/1000000)⟩, ⟨25, true, (370081/1000000)⟩, ⟨567, false, (279443/1000000)⟩, ⟨279, true, (43299/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 68, [65, 18, 35], ⟨124, true, (111907/200000)⟩⟩, ⟨.polynomial 47, [66, 100, 35], ⟨247, true, (395097/1000000)⟩⟩, ⟨.polynomial 2, [79, 9, 25], ⟨257, false, (465127/1000000)⟩⟩, ⟨.polynomial 49, [21, 20, 54], ⟨128, true, (31771/62500)⟩⟩, ⟨.polynomial 50, [103, 21, 42], ⟨278, true, (36951/100000)⟩⟩, ⟨.polynomial 84, [22, 21, 63], ⟨289, true, (99801/200000)⟩⟩, ⟨.polynomial 52, [97, 30, 62], ⟨158, true, (90033/250000)⟩⟩, ⟨.polynomial 4, [12, 70, 116, 107, 85], ⟨29, true, (12843/100000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (12843/100000)⟩, ⟨158, true, (90033/250000)⟩, ⟨289, true, (99801/200000)⟩, ⟨278, true, (36951/100000)⟩, ⟨128, true, (31771/62500)⟩, ⟨257, false, (465127/1000000)⟩, ⟨247, true, (395097/1000000)⟩, ⟨124, true, (111907/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 69, [13, 107, 19, 109, 5], ⟨26, true, (13653/125000)⟩⟩, ⟨.polynomial 85, [58, 108, 9, 110, 6], ⟨236, true, (20307/200000)⟩⟩, ⟨.polynomial 5, [112, 109, 111, 18, 7], ⟨126, true, (187301/1000000)⟩⟩, ⟨.polynomial 70, [112, 6, 66, 110, 8], ⟨268, true, (24753/200000)⟩⟩, ⟨.polynomial 6, [113, 19, 112, 111, 9], ⟨269, true, (173391/1000000)⟩⟩, ⟨.polynomial 54, [111, 73, 109, 108, 50], ⟨358, true, (3841/31250)⟩⟩, ⟨.polynomial 71, [64, 80, 13, 110, 51], ⟨248, true, (21547/200000)⟩⟩, ⟨.polynomial 11, [112, 108, 111, 56, 90], ⟨148, true, (155057/1000000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (155057/1000000)⟩, ⟨248, true, (21547/200000)⟩, ⟨358, true, (3841/31250)⟩, ⟨269, true, (173391/1000000)⟩, ⟨268, true, (24753/200000)⟩, ⟨126, true, (187301/1000000)⟩, ⟨236, true, (20307/200000)⟩, ⟨26, true, (13653/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨148, true, (155057/1000000)⟩, ⟨248, true, (21547/200000)⟩, ⟨358, true, (3841/31250)⟩, ⟨269, true, (173391/1000000)⟩, ⟨268, true, (24753/200000)⟩, ⟨126, true, (187301/1000000)⟩, ⟨236, true, (20307/200000)⟩, ⟨26, true, (13653/125000)⟩, ⟨29, true, (12843/100000)⟩, ⟨158, true, (90033/250000)⟩, ⟨289, true, (99801/200000)⟩, ⟨278, true, (36951/100000)⟩, ⟨128, true, (31771/62500)⟩, ⟨247, true, (395097/1000000)⟩, ⟨124, true, (111907/200000)⟩, ⟨15, true, (68059/200000)⟩, ⟨38, true, (79033/250000)⟩, ⟨13, true, (339989/1000000)⟩, ⟨34, true, (348673/1000000)⟩, ⟨25, true, (370081/1000000)⟩, ⟨567, false, (279443/1000000)⟩, ⟨279, true, (43299/250000)⟩, ⟨127, true, (48553/200000)⟩, ⟨17, true, (30859/200000)⟩, ⟨367, true, (23407/200000)⟩, ⟨27, true, (17619/100000)⟩, ⟨569, false, (487109/1000000)⟩, ⟨168, false, (51807/125000)⟩, ⟨167, false, (225643/1000000)⟩, ⟨146, false, (1372/3125)⟩, ⟨16, true, (153989/1000000)⟩, ⟨56, false, (79227/200000)⟩, ⟨478, true, (118669/1000000)⟩, ⟨137, false, (384219/1000000)⟩, ⟨127, false, (406317/1000000)⟩, ⟨346, true, (155443/1000000)⟩, ⟨169, true, (107327/1000000)⟩, ⟨468, true, (106361/1000000)⟩, ⟨456, true, (86757/500000)⟩, ⟨167, true, (134861/1000000)⟩, ⟨156, true, (202249/500000)⟩, ⟨467, true, (37197/200000)⟩, ⟨146, true, (32091/125000)⟩, ⟨368, true, (32533/250000)⟩, ⟨134, false, (163311/250000)⟩, ⟨678, true, (155081/1000000)⟩, ⟨145, true, (86689/250000)⟩, ⟨257, true, (168169/500000)⟩, ⟨568, true, (94303/500000)⟩, ⟨234, true, (119003/1000000)⟩, ⟨168, true, (50053/250000)⟩, ⟨78, true, (204313/1000000)⟩, ⟨58, true, (171111/500000)⟩, ⟨258, true, (124743/500000)⟩, ⟨129, true, (289/2500)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 60, 64, 66, 67, 68, 69, 71, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 86, [86, 77, 53, 46, 55], ⟨245, true, (182799/1000000)⟩⟩, ⟨.polynomial 72, [48, 10, 54, 76, 63], ⟨578, true, (21589/125000)⟩⟩, ⟨.polynomial 13, [19, 48, 17, 83, 60], ⟨14, true, (30433/100000)⟩⟩, ⟨.polynomial 87, [25, 3, 15, 79, 67], ⟨178, true, (96883/1000000)⟩⟩, ⟨.polynomial 73, [18, 77, 58, 80, 38], ⟨149, true, (4829/31250)⟩⟩, ⟨.polynomial 88, [17, 78, 59, 1, 39], ⟨189, true, (71957/500000)⟩⟩, ⟨.polynomial 89, [87, 42, 84, 1, 35], ⟨139, true, (139663/1000000)⟩⟩, ⟨.polynomial 74, [92, 48, 90, 45, 27], ⟨246, true, (119643/1000000)⟩⟩]
def state46 : List Endpoint := [⟨246, true, (119643/1000000)⟩, ⟨139, true, (139663/1000000)⟩, ⟨189, true, (71957/500000)⟩, ⟨149, true, (4829/31250)⟩, ⟨178, true, (96883/1000000)⟩, ⟨14, true, (30433/100000)⟩, ⟨578, true, (21589/125000)⟩, ⟨245, true, (182799/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [21, 83, 55, 84, 42], ⟨457, true, (83707/500000)⟩⟩, ⟨.polynomial 96, [56, 82, 30, 84, 43], ⟨579, true, (7289/62500)⟩⟩, ⟨.polynomial 56, [26, 87, 62, 90, 67], ⟨48, true, (65089/500000)⟩⟩, ⟨.polynomial 18, [19, 85, 100, 95, 76], ⟨129, true, (115889/1000000)⟩⟩, ⟨.polynomial 19, [96, 84, 15, 2, 38], ⟨279, true, (174013/1000000)⟩⟩, ⟨.polynomial 75, [92, 101, 22, 104, 15, 43, 44], ⟨138, true, (256677/1000000)⟩⟩, ⟨.polynomial 91, [99, 65, 97, 66, 61, 102, 83], ⟨567, true, (155571/1000000)⟩⟩, ⟨.polynomial 92, [65, 99, 9, 100, 51, 68, 77], ⟨689, true, (53583/250000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (53583/250000)⟩, ⟨567, true, (155571/1000000)⟩, ⟨138, true, (256677/1000000)⟩, ⟨279, true, (174013/1000000)⟩, ⟨129, true, (115889/1000000)⟩, ⟨48, true, (65089/500000)⟩, ⟨579, true, (7289/62500)⟩, ⟨457, true, (83707/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 97, [53, 109, 104, 30, 5, 21, 76], ⟨46, true, (102833/1000000)⟩⟩, ⟨.polynomial 59, [65, 110, 105, 103, 69, 22, 77], ⟨56, true, (174163/1000000)⟩⟩, ⟨.polynomial 93, [94, 28, 50, 6, 18, 5, 81], ⟨178, true, (4971/50000)⟩⟩, ⟨.polynomial 24, [105, 99, 28, 68, 31, 101, 63], ⟨258, true, (260517/1000000)⟩⟩, ⟨.polynomial 60, [19, 98, 66, 26, 106, 55, 84], ⟨356, true, (182643/1000000)⟩⟩, ⟨.polynomial 61, [113, 21, 23, 18, 37, 67, 65], ⟨58, true, (87699/250000)⟩⟩, ⟨.polynomial 98, [41, 98, 37, 35, 115, 13, 84], ⟨47, true, (220709/1000000)⟩⟩, ⟨.polynomial 63, [25, 53, 1, 101, 39, 63, 91], ⟨168, true, (51177/250000)⟩⟩]
def state48 : List Endpoint := [⟨168, true, (51177/250000)⟩, ⟨47, true, (220709/1000000)⟩, ⟨58, true, (87699/250000)⟩, ⟨356, true, (182643/1000000)⟩, ⟨258, true, (260517/1000000)⟩, ⟨178, true, (4971/50000)⟩, ⟨56, true, (174163/1000000)⟩, ⟨46, true, (102833/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 76, [104, 29, 25, 102, 111, 66, 51], ⟨234, true, (12381/100000)⟩⟩, ⟨.polynomial 77, [27, 30, 5, 103, 112, 65, 52], ⟨235, true, (204769/1000000)⟩⟩, ⟨.polynomial 78, [44, 101, 108, 49, 118, 102, 59], ⟨45, true, (1311/5000)⟩⟩, ⟨.polynomial 99, [112, 100, 30, 102, 111, 66, 53], ⟨127, true, (243/1000)⟩⟩, ⟨.polynomial 80, [110, 4, 74, 71, 107, 65, 72], ⟨568, true, (9701/50000)⟩⟩, ⟨.polynomial 100, [48, 10, 44, 40, 122, 27, 91], ⟨78, true, (106861/500000)⟩⟩, ⟨.polynomial 28, [37, 13, 22], ⟨24, true, (3317/10000)⟩⟩, ⟨.polynomial 29, [38, 13, 116], ⟨25, true, (376387/1000000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (376387/1000000)⟩, ⟨24, true, (3317/10000)⟩, ⟨78, true, (106861/500000)⟩, ⟨568, true, (9701/50000)⟩, ⟨127, true, (243/1000)⟩, ⟨45, true, (1311/5000)⟩, ⟨235, true, (204769/1000000)⟩, ⟨234, true, (12381/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨25, true, (376387/1000000)⟩, ⟨24, true, (3317/10000)⟩, ⟨78, true, (106861/500000)⟩, ⟨568, true, (9701/50000)⟩, ⟨127, true, (243/1000)⟩, ⟨45, true, (1311/5000)⟩, ⟨235, true, (204769/1000000)⟩, ⟨234, true, (12381/100000)⟩, ⟨168, true, (51177/250000)⟩, ⟨47, true, (220709/1000000)⟩, ⟨58, true, (87699/250000)⟩, ⟨356, true, (182643/1000000)⟩, ⟨258, true, (260517/1000000)⟩, ⟨178, true, (4971/50000)⟩, ⟨56, true, (174163/1000000)⟩, ⟨46, true, (102833/1000000)⟩, ⟨689, true, (53583/250000)⟩, ⟨567, true, (155571/1000000)⟩, ⟨138, true, (256677/1000000)⟩, ⟨279, true, (174013/1000000)⟩, ⟨129, true, (115889/1000000)⟩, ⟨579, true, (7289/62500)⟩, ⟨457, true, (83707/500000)⟩, ⟨246, true, (119643/1000000)⟩, ⟨139, true, (139663/1000000)⟩, ⟨189, true, (71957/500000)⟩, ⟨14, true, (30433/100000)⟩, ⟨578, true, (21589/125000)⟩, ⟨148, true, (155057/1000000)⟩, ⟨248, true, (21547/200000)⟩, ⟨268, true, (24753/200000)⟩, ⟨126, true, (187301/1000000)⟩, ⟨236, true, (20307/200000)⟩, ⟨26, true, (13653/125000)⟩, ⟨15, true, (68059/200000)⟩, ⟨38, true, (79033/250000)⟩, ⟨17, true, (30859/200000)⟩, ⟨367, true, (23407/200000)⟩, ⟨27, true, (17619/100000)⟩, ⟨167, false, (225643/1000000)⟩, ⟨16, true, (153989/1000000)⟩, ⟨478, true, (118669/1000000)⟩, ⟨467, true, (37197/200000)⟩, ⟨146, true, (32091/125000)⟩, ⟨678, true, (155081/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 32, 33, 36, 37, 38, 39, 47, 48, 55, 56, 57, 60, 62, 64, 73, 74, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [32, 31, 68], ⟨123, true, (95459/250000)⟩⟩, ⟨.polynomial 95, [33, 74, 38], ⟨237, true, (31157/100000)⟩⟩, ⟨.polynomial 65, [25, 33, 45], ⟨124, true, (70459/125000)⟩⟩, ⟨.polynomial 33, [26, 76, 45], ⟨247, true, (99657/250000)⟩⟩, ⟨.polynomial 34, [79, 77, 21], ⟨257, true, (341571/1000000)⟩⟩, ⟨.polynomial 35, [56, 24, 26], ⟨257, false, (28897/62500)⟩⟩, ⟨.polynomial 81, [79, 36, 50], ⟨278, true, (185923/500000)⟩⟩, ⟨.polynomial 36, [29, 73, 72], ⟨145, true, (176707/500000)⟩⟩]
def state50 : List Endpoint := [⟨145, true, (176707/500000)⟩, ⟨278, true, (185923/500000)⟩, ⟨257, false, (28897/62500)⟩, ⟨257, true, (341571/1000000)⟩, ⟨247, true, (99657/250000)⟩, ⟨124, true, (70459/125000)⟩, ⟨237, true, (31157/100000)⟩, ⟨123, true, (95459/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [73, 35, 21], ⟨158, true, (91283/250000)⟩⟩, ⟨.polynomial 38, [26, 30, 71], ⟨569, true, (73039/200000)⟩⟩, ⟨.polynomial 82, [18, 49], ⟨678, true, (31911/200000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (323293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 35, 27, 45, 47, 89, 82], ⟨368, true, (13169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 43, 91, 46, 39, 10, 41], ⟨146, true, (262063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 44, 92, 47, 23, 10, 55], ⟨467, true, (191929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [74, 45, 93, 48, 49, 91, 6], ⟨156, true, (407761/1000000)⟩⟩]
def state51 : List Endpoint := [⟨156, true, (407761/1000000)⟩, ⟨467, true, (191929/1000000)⟩, ⟨146, true, (262063/1000000)⟩, ⟨368, true, (13169/100000)⟩, ⟨134, false, (323293/500000)⟩, ⟨678, true, (31911/200000)⟩, ⟨569, true, (73039/200000)⟩, ⟨158, true, (91283/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 46, 94, 49, 52, 20, 29], ⟨167, true, (34397/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 85, 57, 98, 22, 89, 9], ⟨456, true, (87723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [74, 5, 96, 99, 97, 42, 43], ⟨169, true, (10913/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [71, 3, 50, 94, 26, 91, 90], ⟨346, true, (158589/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [72, 4, 51, 95, 49, 87, 48], ⟨468, true, (13387/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [73, 86, 25, 16, 73], ⟨127, false, (100271/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [74, 87, 26, 17, 21, 70], ⟨137, false, (378191/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [75, 88, 27, 18, 52, 90, 51], ⟨478, true, (24001/200000)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (24001/200000)⟩, ⟨137, false, (378191/1000000)⟩, ⟨127, false, (100271/250000)⟩, ⟨468, true, (13387/125000)⟩, ⟨346, true, (158589/1000000)⟩, ⟨169, true, (10913/100000)⟩, ⟨456, true, (87723/500000)⟩, ⟨167, true, (34397/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [76, 89, 28, 19, 36, 15], ⟨578, true, (178239/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 42, 98, 100, 25, 63], ⟨26, true, (27787/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 43, 99, 101, 86, 106], ⟨56, false, (393713/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 44, 100, 102, 110, 61, 63], ⟨16, true, (155071/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [22, 45, 101, 103, 34, 26], ⟨236, true, (103859/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [23, 46, 102, 104, 105, 33], ⟨126, true, (188473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [24, 47, 103, 105, 42, 23], ⟨268, true, (31799/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [25, 48, 104, 106, 105, 50], ⟨269, true, (43649/250000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (43649/250000)⟩, ⟨268, true, (31799/250000)⟩, ⟨126, true, (188473/1000000)⟩, ⟨236, true, (103859/1000000)⟩, ⟨16, true, (155071/1000000)⟩, ⟨56, false, (393713/1000000)⟩, ⟨26, true, (27787/250000)⟩, ⟨578, true, (178239/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [26, 49, 105, 107, 86, 24, 98], ⟨146, false, (86819/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [27, 50, 106, 108, 11, 98], ⟨167, false, (110513/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [28, 51, 107, 109, 84, 25, 47], ⟨168, false, (408233/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [86, 25, 3, 110, 86], ⟨569, false, (485393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [82, 101, 102, 58, 37, 36, 119], ⟨27, true, (35861/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [83, 102, 103, 59, 17, 48, 105], ⟨367, true, (118661/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 100, 59, 55, 72, 10, 117], ⟨17, true, (77647/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 101, 60, 56, 115, 9, 59], ⟨127, true, (244093/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (244093/1000000)⟩, ⟨17, true, (77647/500000)⟩, ⟨367, true, (118661/1000000)⟩, ⟨27, true, (35861/200000)⟩, ⟨569, false, (485393/1000000)⟩, ⟨168, false, (408233/1000000)⟩, ⟨167, false, (110513/500000)⟩, ⟨146, false, (86819/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨127, true, (244093/1000000)⟩, ⟨17, true, (77647/500000)⟩, ⟨367, true, (118661/1000000)⟩, ⟨27, true, (35861/200000)⟩, ⟨569, false, (485393/1000000)⟩, ⟨168, false, (408233/1000000)⟩, ⟨167, false, (110513/500000)⟩, ⟨146, false, (86819/200000)⟩, ⟨269, true, (43649/250000)⟩, ⟨268, true, (31799/250000)⟩, ⟨126, true, (188473/1000000)⟩, ⟨236, true, (103859/1000000)⟩, ⟨16, true, (155071/1000000)⟩, ⟨56, false, (393713/1000000)⟩, ⟨26, true, (27787/250000)⟩, ⟨578, true, (178239/1000000)⟩, ⟨478, true, (24001/200000)⟩, ⟨137, false, (378191/1000000)⟩, ⟨127, false, (100271/250000)⟩, ⟨468, true, (13387/125000)⟩, ⟨346, true, (158589/1000000)⟩, ⟨169, true, (10913/100000)⟩, ⟨456, true, (87723/500000)⟩, ⟨167, true, (34397/250000)⟩, ⟨156, true, (407761/1000000)⟩, ⟨467, true, (191929/1000000)⟩, ⟨146, true, (262063/1000000)⟩, ⟨368, true, (13169/100000)⟩, ⟨134, false, (323293/500000)⟩, ⟨678, true, (31911/200000)⟩, ⟨145, true, (176707/500000)⟩, ⟨257, true, (341571/1000000)⟩, ⟨78, true, (106861/500000)⟩, ⟨568, true, (9701/50000)⟩, ⟨235, true, (204769/1000000)⟩, ⟨234, true, (12381/100000)⟩, ⟨168, true, (51177/250000)⟩, ⟨58, true, (87699/250000)⟩, ⟨258, true, (260517/1000000)⟩, ⟨178, true, (4971/50000)⟩, ⟨56, true, (174163/1000000)⟩, ⟨46, true, (102833/1000000)⟩, ⟨689, true, (53583/250000)⟩, ⟨567, true, (155571/1000000)⟩, ⟨138, true, (256677/1000000)⟩, ⟨129, true, (115889/1000000)⟩, ⟨579, true, (7289/62500)⟩, ⟨246, true, (119643/1000000)⟩, ⟨148, true, (155057/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 42, 43, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 68, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [4, 66, 46, 43, 78, 8], ⟨279, true, (87459/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [5, 67, 47, 44, 5], ⟨567, false, (275769/1000000)⟩⟩, ⟨.polynomial 42, [16, 42, 81], ⟨25, true, (378311/1000000)⟩⟩, ⟨.polynomial 66, [88, 44, 23], ⟨34, true, (177211/500000)⟩⟩, ⟨.polynomial 43, [89, 16, 76], ⟨13, true, (341071/1000000)⟩⟩, ⟨.polynomial 44, [90, 87, 32], ⟨38, true, (31769/100000)⟩⟩, ⟨.polynomial 45, [90, 7, 75], ⟨15, true, (170647/500000)⟩⟩, ⟨.polynomial 67, [18, 84, 9], ⟨237, true, (986/3125)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (986/3125)⟩, ⟨15, true, (170647/500000)⟩, ⟨38, true, (31769/100000)⟩, ⟨13, true, (341071/1000000)⟩, ⟨34, true, (177211/500000)⟩, ⟨25, true, (378311/1000000)⟩, ⟨567, false, (275769/1000000)⟩, ⟨279, true, (87459/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 68, [55, 18, 34], ⟨124, true, (570179/1000000)⟩⟩, ⟨.polynomial 47, [56, 86, 34], ⟨247, true, (101143/250000)⟩⟩, ⟨.polynomial 2, [65, 9, 56], ⟨257, false, (461447/1000000)⟩⟩, ⟨.polynomial 49, [21, 20, 47], ⟨128, true, (520377/1000000)⟩⟩, ⟨.polynomial 50, [89, 21, 41], ⟨278, true, (379751/1000000)⟩⟩, ⟨.polynomial 84, [22, 21, 55], ⟨289, true, (129031/250000)⟩⟩, ⟨.polynomial 52, [83, 29, 53], ⟨158, true, (370659/1000000)⟩⟩, ⟨.polynomial 4, [12, 60, 102, 93, 71], ⟨29, true, (129699/1000000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (129699/1000000)⟩, ⟨158, true, (370659/1000000)⟩, ⟨289, true, (129031/250000)⟩, ⟨278, true, (379751/1000000)⟩, ⟨128, true, (520377/1000000)⟩, ⟨257, false, (461447/1000000)⟩, ⟨247, true, (101143/250000)⟩, ⟨124, true, (570179/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 69, [13, 93, 19, 95, 5], ⟨26, true, (112381/1000000)⟩⟩, ⟨.polynomial 85, [51, 94, 9, 96, 6], ⟨236, true, (104859/1000000)⟩⟩, ⟨.polynomial 5, [98, 95, 97, 18, 7], ⟨126, true, (189063/1000000)⟩⟩, ⟨.polynomial 70, [98, 6, 57, 96, 8], ⟨268, true, (129039/1000000)⟩⟩, ⟨.polynomial 6, [99, 19, 98, 97, 9], ⟨269, true, (175121/1000000)⟩⟩, ⟨.polynomial 54, [97, 65, 95, 94, 49], ⟨358, true, (31303/250000)⟩⟩, ⟨.polynomial 71, [57, 70, 13, 96, 50], ⟨248, true, (1117/10000)⟩⟩, ⟨.polynomial 11, [98, 94, 97, 53, 76], ⟨148, true, (78187/500000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (78187/500000)⟩, ⟨248, true, (1117/10000)⟩, ⟨358, true, (31303/250000)⟩, ⟨269, true, (175121/1000000)⟩, ⟨268, true, (129039/1000000)⟩, ⟨126, true, (189063/1000000)⟩, ⟨236, true, (104859/1000000)⟩, ⟨26, true, (112381/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 86, [104, 95, 62, 54, 73], ⟨245, true, (189527/1000000)⟩⟩, ⟨.polynomial 72, [56, 10, 63, 94, 81], ⟨578, true, (90249/500000)⟩⟩, ⟨.polynomial 13, [21, 56, 19, 101, 78], ⟨14, true, (38481/125000)⟩⟩, ⟨.polynomial 73, [18, 94, 72, 97, 45], ⟨149, true, (159079/1000000)⟩⟩, ⟨.polynomial 88, [16, 95, 73, 67, 46], ⟨189, true, (149387/1000000)⟩⟩, ⟨.polynomial 89, [104, 50, 101, 1, 36], ⟨139, true, (72023/500000)⟩⟩, ⟨.polynomial 74, [109, 55, 107, 52, 28], ⟨246, true, (123893/1000000)⟩⟩, ⟨.polynomial 16, [21, 100, 62, 101, 49], ⟨457, true, (173009/1000000)⟩⟩]
def state58 : List Endpoint := [⟨457, true, (173009/1000000)⟩, ⟨246, true, (123893/1000000)⟩, ⟨139, true, (72023/500000)⟩, ⟨189, true, (149387/1000000)⟩, ⟨149, true, (159079/1000000)⟩, ⟨14, true, (38481/125000)⟩, ⟨578, true, (90249/500000)⟩, ⟨245, true, (189527/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 96, [63, 99, 31, 101, 50], ⟨579, true, (119759/1000000)⟩⟩, ⟨.polynomial 56, [27, 104, 70, 107, 84], ⟨48, true, (66091/500000)⟩⟩, ⟨.polynomial 18, [18, 102, 117, 112, 93], ⟨129, true, (29017/250000)⟩⟩, ⟨.polynomial 19, [113, 101, 14, 2, 39], ⟨279, true, (7047/40000)⟩⟩, ⟨.polynomial 75, [109, 118, 21, 121, 14, 48, 49], ⟨138, true, (130993/500000)⟩⟩, ⟨.polynomial 91, [116, 69, 114, 74, 68, 119, 100], ⟨567, true, (79831/500000)⟩⟩, ⟨.polynomial 92, [74, 116, 9, 117, 59, 76, 94], ⟨689, true, (110327/500000)⟩⟩, ⟨.polynomial 97, [58, 126, 121, 30, 5, 20, 93], ⟨46, true, (52409/500000)⟩⟩]
def state59 : List Endpoint := [⟨46, true, (52409/500000)⟩, ⟨689, true, (110327/500000)⟩, ⟨567, true, (79831/500000)⟩, ⟨138, true, (130993/500000)⟩, ⟨279, true, (7047/40000)⟩, ⟨129, true, (29017/250000)⟩, ⟨48, true, (66091/500000)⟩, ⟨579, true, (119759/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨46, true, (52409/500000)⟩, ⟨689, true, (110327/500000)⟩, ⟨567, true, (79831/500000)⟩, ⟨138, true, (130993/500000)⟩, ⟨279, true, (7047/40000)⟩, ⟨129, true, (29017/250000)⟩, ⟨579, true, (119759/1000000)⟩, ⟨457, true, (173009/1000000)⟩, ⟨246, true, (123893/1000000)⟩, ⟨139, true, (72023/500000)⟩, ⟨189, true, (149387/1000000)⟩, ⟨14, true, (38481/125000)⟩, ⟨578, true, (90249/500000)⟩, ⟨245, true, (189527/1000000)⟩, ⟨148, true, (78187/500000)⟩, ⟨248, true, (1117/10000)⟩, ⟨358, true, (31303/250000)⟩, ⟨269, true, (175121/1000000)⟩, ⟨268, true, (129039/1000000)⟩, ⟨126, true, (189063/1000000)⟩, ⟨236, true, (104859/1000000)⟩, ⟨26, true, (112381/1000000)⟩, ⟨158, true, (370659/1000000)⟩, ⟨289, true, (129031/250000)⟩, ⟨278, true, (379751/1000000)⟩, ⟨128, true, (520377/1000000)⟩, ⟨247, true, (101143/250000)⟩, ⟨15, true, (170647/500000)⟩, ⟨38, true, (31769/100000)⟩, ⟨34, true, (177211/500000)⟩, ⟨25, true, (378311/1000000)⟩, ⟨17, true, (77647/500000)⟩, ⟨367, true, (118661/1000000)⟩, ⟨27, true, (35861/200000)⟩, ⟨569, false, (485393/1000000)⟩, ⟨168, false, (408233/1000000)⟩, ⟨167, false, (110513/500000)⟩, ⟨16, true, (155071/1000000)⟩, ⟨478, true, (24001/200000)⟩, ⟨137, false, (378191/1000000)⟩, ⟨468, true, (13387/125000)⟩, ⟨346, true, (158589/1000000)⟩, ⟨167, true, (34397/250000)⟩, ⟨156, true, (407761/1000000)⟩, ⟨467, true, (191929/1000000)⟩, ⟨146, true, (262063/1000000)⟩, ⟨368, true, (13169/100000)⟩, ⟨134, false, (323293/500000)⟩, ⟨678, true, (31911/200000)⟩, ⟨145, true, (176707/500000)⟩, ⟨568, true, (9701/50000)⟩, ⟨234, true, (12381/100000)⟩, ⟨58, true, (87699/250000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 33, 34, 36, 37, 41, 42, 43, 44, 45, 46, 52, 56, 57, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 73, 75, 77, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 59, [50, 90, 85, 83, 52, 19, 57], ⟨56, true, (177413/1000000)⟩⟩, ⟨.polynomial 93, [74, 24, 39, 6, 15, 5, 61], ⟨178, true, (20417/200000)⟩⟩, ⟨.polynomial 24, [85, 79, 24, 53, 27, 81, 49], ⟨258, true, (16887/62500)⟩⟩, ⟨.polynomial 60, [16, 78, 52, 23, 86, 44, 64], ⟨356, true, (187959/1000000)⟩⟩, ⟨.polynomial 61, [93, 18, 20, 15, 32, 53, 51], ⟨58, true, (180679/500000)⟩⟩, ⟨.polynomial 98, [35, 78, 32, 31, 95, 12, 64], ⟨47, true, (226589/1000000)⟩⟩, ⟨.polynomial 63, [22, 43, 1, 81, 34, 49, 71], ⟨168, true, (208289/1000000)⟩⟩, ⟨.polynomial 76, [84, 26, 22, 82, 91, 52, 42], ⟨234, true, (128217/1000000)⟩⟩]
def state60 : List Endpoint := [⟨234, true, (128217/1000000)⟩, ⟨168, true, (208289/1000000)⟩, ⟨47, true, (226589/1000000)⟩, ⟨58, true, (180679/500000)⟩, ⟨356, true, (187959/1000000)⟩, ⟨258, true, (16887/62500)⟩, ⟨178, true, (20417/200000)⟩, ⟨56, true, (177413/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [24, 27, 5, 83, 92, 51, 43], ⟨235, true, (106217/500000)⟩⟩, ⟨.polynomial 78, [38, 81, 88, 40, 98, 82, 48], ⟨45, true, (268119/1000000)⟩⟩, ⟨.polynomial 99, [92, 80, 27, 82, 91, 52, 44], ⟨127, true, (24809/100000)⟩⟩, ⟨.polynomial 80, [90, 4, 60, 57, 87, 51, 58], ⟨568, true, (24937/125000)⟩⟩, ⟨.polynomial 100, [42, 10, 39, 36, 102, 24, 71], ⟨78, true, (110699/500000)⟩⟩, ⟨.polynomial 28, [34, 13, 21], ⟨24, true, (85273/250000)⟩⟩, ⟨.polynomial 29, [35, 13, 96], ⟨25, true, (191397/500000)⟩⟩, ⟨.polynomial 64, [35, 34, 90], ⟨123, true, (193461/500000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (193461/500000)⟩, ⟨25, true, (191397/500000)⟩, ⟨24, true, (85273/250000)⟩, ⟨78, true, (110699/500000)⟩, ⟨568, true, (24937/125000)⟩, ⟨127, true, (24809/100000)⟩, ⟨45, true, (268119/1000000)⟩, ⟨235, true, (106217/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 95, [36, 96, 48], ⟨237, true, (7913/25000)⟩⟩, ⟨.polynomial 65, [25, 36, 62], ⟨124, true, (575019/1000000)⟩⟩, ⟨.polynomial 33, [26, 98, 62], ⟨247, true, (204411/500000)⟩⟩, ⟨.polynomial 34, [101, 99, 21], ⟨257, true, (172831/500000)⟩⟩, ⟨.polynomial 35, [78, 24, 26], ⟨257, false, (91411/200000)⟩⟩, ⟨.polynomial 81, [101, 39, 69], ⟨278, true, (190797/500000)⟩⟩, ⟨.polynomial 36, [29, 95, 94], ⟨145, true, (359009/1000000)⟩⟩, ⟨.polynomial 37, [95, 35, 21], ⟨158, true, (375583/1000000)⟩⟩]
def state62 : List Endpoint := [⟨158, true, (375583/1000000)⟩, ⟨145, true, (359009/1000000)⟩, ⟨278, true, (190797/500000)⟩, ⟨257, false, (91411/200000)⟩, ⟨257, true, (172831/500000)⟩, ⟨247, true, (204411/500000)⟩, ⟨124, true, (575019/1000000)⟩, ⟨237, true, (7913/25000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 38, [26, 30, 93], ⟨569, true, (372421/1000000)⟩⟩, ⟨.polynomial 82, [18, 61], ⟨678, true, (81643/500000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (640991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [95, 35, 27, 48, 55, 111, 104], ⟨368, true, (4167/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 46, 113, 49, 39, 10, 42], ⟨146, true, (133589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 47, 114, 50, 23, 10, 67], ⟨467, true, (49239/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [96, 48, 115, 51, 57, 113, 6], ⟨156, true, (82149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [97, 49, 116, 52, 62, 20, 29], ⟨167, true, (140821/1000000)⟩⟩]
def state63 : List Endpoint := [⟨167, true, (140821/1000000)⟩, ⟨156, true, (82149/200000)⟩, ⟨467, true, (49239/250000)⟩, ⟨146, true, (133589/500000)⟩, ⟨368, true, (4167/31250)⟩, ⟨134, false, (640991/1000000)⟩, ⟨678, true, (81643/500000)⟩, ⟨569, true, (372421/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨167, true, (140821/1000000)⟩, ⟨156, true, (82149/200000)⟩, ⟨467, true, (49239/250000)⟩, ⟨146, true, (133589/500000)⟩, ⟨368, true, (4167/31250)⟩, ⟨134, false, (640991/1000000)⟩, ⟨678, true, (81643/500000)⟩, ⟨569, true, (372421/1000000)⟩, ⟨158, true, (375583/1000000)⟩, ⟨145, true, (359009/1000000)⟩, ⟨278, true, (190797/500000)⟩, ⟨257, false, (91411/200000)⟩, ⟨257, true, (172831/500000)⟩, ⟨237, true, (7913/25000)⟩, ⟨123, true, (193461/500000)⟩, ⟨25, true, (191397/500000)⟩, ⟨24, true, (85273/250000)⟩, ⟨78, true, (110699/500000)⟩, ⟨568, true, (24937/125000)⟩, ⟨127, true, (24809/100000)⟩, ⟨45, true, (268119/1000000)⟩, ⟨235, true, (106217/500000)⟩, ⟨234, true, (128217/1000000)⟩, ⟨168, true, (208289/1000000)⟩, ⟨58, true, (180679/500000)⟩, ⟨356, true, (187959/1000000)⟩, ⟨258, true, (16887/62500)⟩, ⟨178, true, (20417/200000)⟩, ⟨56, true, (177413/1000000)⟩, ⟨46, true, (52409/500000)⟩, ⟨689, true, (110327/500000)⟩, ⟨567, true, (79831/500000)⟩, ⟨138, true, (130993/500000)⟩, ⟨279, true, (7047/40000)⟩, ⟨129, true, (29017/250000)⟩, ⟨579, true, (119759/1000000)⟩, ⟨457, true, (173009/1000000)⟩, ⟨246, true, (123893/1000000)⟩, ⟨139, true, (72023/500000)⟩, ⟨189, true, (149387/1000000)⟩, ⟨148, true, (78187/500000)⟩, ⟨248, true, (1117/10000)⟩, ⟨126, true, (189063/1000000)⟩, ⟨15, true, (170647/500000)⟩, ⟨17, true, (77647/500000)⟩, ⟨27, true, (35861/200000)⟩, ⟨16, true, (155071/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 51, 59, 63, 65, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 69, 46, 82, 20, 73, 9], ⟨456, true, (44267/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [58, 5, 80, 83, 81, 39, 40], ⟨169, true, (110759/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [55, 3, 44, 78, 24, 75, 74], ⟨346, true, (40189/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [56, 4, 45, 79, 44, 71, 43], ⟨468, true, (27311/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [57, 70, 23, 16, 57], ⟨127, false, (396993/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [58, 71, 24, 17, 19, 54], ⟨137, false, (186667/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [59, 72, 25, 18, 47, 74, 46], ⟨478, true, (24259/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [60, 73, 26, 19, 33, 15], ⟨578, true, (92713/500000)⟩⟩]
def state64 : List Endpoint := [⟨578, true, (92713/500000)⟩, ⟨478, true, (24259/200000)⟩, ⟨137, false, (186667/500000)⟩, ⟨127, false, (396993/1000000)⟩, ⟨468, true, (27311/250000)⟩, ⟨346, true, (40189/250000)⟩, ⟨169, true, (110759/1000000)⟩, ⟨456, true, (44267/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 39, 82, 84, 23, 53], ⟨26, true, (114373/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 40, 83, 85, 70, 90], ⟨56, false, (390279/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 41, 84, 86, 94, 53, 54], ⟨16, true, (156197/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [22, 42, 85, 87, 32, 24], ⟨236, true, (107629/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [23, 43, 86, 88, 89, 31], ⟨126, true, (191693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [24, 44, 87, 89, 39, 23], ⟨268, true, (132623/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [25, 45, 88, 90, 89, 47], ⟨269, true, (8853/50000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [26, 46, 89, 91, 70, 24, 82], ⟨146, false, (427829/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, false, (427829/1000000)⟩, ⟨269, true, (8853/50000)⟩, ⟨268, true, (132623/1000000)⟩, ⟨126, true, (191693/1000000)⟩, ⟨236, true, (107629/1000000)⟩, ⟨16, true, (156197/1000000)⟩, ⟨56, false, (390279/1000000)⟩, ⟨26, true, (114373/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [27, 47, 90, 92, 11, 82], ⟨167, false, (216513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [28, 48, 91, 93, 68, 25, 44], ⟨168, false, (50071/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [70, 25, 3, 94, 70], ⟨569, false, (482929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [67, 85, 86, 55, 35, 34, 103], ⟨27, true, (181917/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [68, 86, 87, 56, 17, 45, 89], ⟨367, true, (59949/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 84, 56, 52, 64, 10, 101], ⟨17, true, (156487/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 85, 57, 53, 97, 7], ⟨279, true, (35511/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [4, 86, 58, 54, 4], ⟨567, false, (27017/100000)⟩⟩]
def state66 : List Endpoint := [⟨567, false, (27017/100000)⟩, ⟨279, true, (35511/200000)⟩, ⟨17, true, (156487/1000000)⟩, ⟨367, true, (59949/500000)⟩, ⟨27, true, (181917/1000000)⟩, ⟨569, false, (482929/1000000)⟩, ⟨168, false, (50071/125000)⟩, ⟨167, false, (216513/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 42, [15, 52, 100], ⟨25, true, (192393/500000)⟩⟩, ⟨.polynomial 66, [107, 54, 22], ⟨34, true, (179287/500000)⟩⟩, ⟨.polynomial 43, [108, 15, 95], ⟨13, true, (342197/1000000)⟩⟩, ⟨.polynomial 44, [109, 106, 31], ⟨38, true, (19959/62500)⟩⟩, ⟨.polynomial 45, [109, 6, 94], ⟨15, true, (342487/1000000)⟩⟩, ⟨.polynomial 67, [17, 103, 8], ⟨237, true, (320527/1000000)⟩⟩, ⟨.polynomial 68, [67, 17, 33], ⟨124, true, (145691/250000)⟩⟩, ⟨.polynomial 47, [68, 105, 33], ⟨247, true, (413849/1000000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (413849/1000000)⟩, ⟨124, true, (145691/250000)⟩, ⟨237, true, (320527/1000000)⟩, ⟨15, true, (342487/1000000)⟩, ⟨38, true, (19959/62500)⟩, ⟨13, true, (342197/1000000)⟩, ⟨34, true, (179287/500000)⟩, ⟨25, true, (192393/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 101, [108, 19, 33], ⟨125, true, (347719/500000)⟩⟩, ⟨.polynomial 2, [85, 10, 68], ⟨257, false, (18227/40000)⟩⟩, ⟨.polynomial 49, [21, 20, 57], ⟨128, true, (106521/200000)⟩⟩, ⟨.polynomial 50, [109, 21, 41], ⟨278, true, (388909/1000000)⟩⟩, ⟨.polynomial 84, [22, 21, 66], ⟨289, true, (530337/1000000)⟩⟩, ⟨.polynomial 52, [103, 29, 64], ⟨158, true, (380511/1000000)⟩⟩, ⟨.polynomial 4, [13, 72, 122, 113, 91], ⟨29, true, (3267/25000)⟩⟩, ⟨.polynomial 69, [14, 113, 19, 115, 5], ⟨26, true, (5783/50000)⟩⟩]
def state68 : List Endpoint := [⟨26, true, (5783/50000)⟩, ⟨29, true, (3267/25000)⟩, ⟨158, true, (380511/1000000)⟩, ⟨289, true, (530337/1000000)⟩, ⟨278, true, (388909/1000000)⟩, ⟨128, true, (106521/200000)⟩, ⟨257, false, (18227/40000)⟩, ⟨125, true, (347719/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨26, true, (5783/50000)⟩, ⟨29, true, (3267/25000)⟩, ⟨158, true, (380511/1000000)⟩, ⟨289, true, (530337/1000000)⟩, ⟨278, true, (388909/1000000)⟩, ⟨128, true, (106521/200000)⟩, ⟨257, false, (18227/40000)⟩, ⟨125, true, (347719/500000)⟩, ⟨247, true, (413849/1000000)⟩, ⟨124, true, (145691/250000)⟩, ⟨237, true, (320527/1000000)⟩, ⟨15, true, (342487/1000000)⟩, ⟨38, true, (19959/62500)⟩, ⟨13, true, (342197/1000000)⟩, ⟨34, true, (179287/500000)⟩, ⟨25, true, (192393/500000)⟩, ⟨567, false, (27017/100000)⟩, ⟨279, true, (35511/200000)⟩, ⟨17, true, (156487/1000000)⟩, ⟨367, true, (59949/500000)⟩, ⟨27, true, (181917/1000000)⟩, ⟨569, false, (482929/1000000)⟩, ⟨168, false, (50071/125000)⟩, ⟨167, false, (216513/1000000)⟩, ⟨146, false, (427829/1000000)⟩, ⟨16, true, (156197/1000000)⟩, ⟨56, false, (390279/1000000)⟩, ⟨478, true, (24259/200000)⟩, ⟨137, false, (186667/500000)⟩, ⟨127, false, (396993/1000000)⟩, ⟨468, true, (27311/250000)⟩, ⟨346, true, (40189/250000)⟩, ⟨169, true, (110759/1000000)⟩, ⟨456, true, (44267/250000)⟩, ⟨167, true, (140821/1000000)⟩, ⟨156, true, (82149/200000)⟩, ⟨467, true, (49239/250000)⟩, ⟨146, true, (133589/500000)⟩, ⟨368, true, (4167/31250)⟩, ⟨134, false, (640991/1000000)⟩, ⟨678, true, (81643/500000)⟩, ⟨145, true, (359009/1000000)⟩, ⟨257, true, (172831/500000)⟩, ⟨78, true, (110699/500000)⟩, ⟨568, true, (24937/125000)⟩, ⟨127, true, (24809/100000)⟩, ⟨235, true, (106217/500000)⟩, ⟨234, true, (128217/1000000)⟩, ⟨168, true, (208289/1000000)⟩, ⟨58, true, (180679/500000)⟩, ⟨258, true, (16887/62500)⟩, ⟨178, true, (20417/200000)⟩, ⟨138, true, (130993/500000)⟩, ⟨129, true, (29017/250000)⟩, ⟨148, true, (78187/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 52, 57, 58, 59, 61, 62, 63, 64, 66, 67, 72, 74, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 85, [46, 82, 10, 84, 6], ⟨236, true, (108773/1000000)⟩⟩, ⟨.polynomial 5, [8, 83, 85, 46, 7], ⟨126, true, (192567/1000000)⟩⟩, ⟨.polynomial 70, [86, 6, 52, 84, 8], ⟨268, true, (134517/1000000)⟩⟩, ⟨.polynomial 6, [87, 20, 86, 85, 9], ⟨269, true, (88939/500000)⟩⟩, ⟨.polynomial 54, [85, 56, 83, 82, 43], ⟨358, true, (3979/31250)⟩⟩, ⟨.polynomial 71, [52, 59, 14, 84, 44], ⟨248, true, (115831/1000000)⟩⟩, ⟨.polynomial 11, [86, 82, 85, 47, 64], ⟨148, true, (3937/25000)⟩⟩, ⟨.polynomial 86, [14, 83, 57, 48, 62], ⟨245, true, (24457/125000)⟩⟩]
def state69 : List Endpoint := [⟨245, true, (24457/125000)⟩, ⟨148, true, (3937/25000)⟩, ⟨248, true, (115831/1000000)⟩, ⟨358, true, (3979/31250)⟩, ⟨269, true, (88939/500000)⟩, ⟨268, true, (134517/1000000)⟩, ⟨126, true, (192567/1000000)⟩, ⟨236, true, (108773/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [50, 10, 58, 82, 69], ⟨578, true, (37493/200000)⟩⟩, ⟨.polynomial 13, [22, 50, 20, 89, 66], ⟨14, true, (155541/500000)⟩⟩, ⟨.polynomial 73, [19, 82, 63, 85, 39], ⟨149, true, (163709/1000000)⟩⟩, ⟨.polynomial 88, [16, 83, 64, 62, 40], ⟨189, true, (77307/500000)⟩⟩, ⟨.polynomial 89, [92, 44, 89, 1, 36], ⟨139, true, (148827/1000000)⟩⟩, ⟨.polynomial 74, [97, 49, 95, 46, 29], ⟨246, true, (128749/1000000)⟩⟩, ⟨.polynomial 16, [22, 88, 56, 89, 43], ⟨457, true, (177923/1000000)⟩⟩, ⟨.polynomial 96, [57, 87, 32, 89, 44], ⟨579, true, (122569/1000000)⟩⟩]
def state70 : List Endpoint := [⟨579, true, (122569/1000000)⟩, ⟨457, true, (177923/1000000)⟩, ⟨246, true, (128749/1000000)⟩, ⟨139, true, (148827/1000000)⟩, ⟨189, true, (77307/500000)⟩, ⟨149, true, (163709/1000000)⟩, ⟨14, true, (155541/500000)⟩, ⟨578, true, (37493/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 18, [17, 89, 103, 99, 80], ⟨129, true, (58103/500000)⟩⟩, ⟨.polynomial 19, [100, 88, 13, 1, 38], ⟨279, true, (178793/1000000)⟩⟩, ⟨.polynomial 102, [27, 104, 11, 18, 12, 43, 77], ⟨46, true, (26957/250000)⟩⟩, ⟨.polynomial 75, [97, 105, 21, 108, 14, 44, 45], ⟨138, true, (267847/1000000)⟩⟩, ⟨.polynomial 91, [104, 63, 102, 69, 62, 106, 88], ⟨567, true, (40899/250000)⟩⟩, ⟨.polynomial 103, [98, 104, 53, 67, 8, 105, 82], ⟨369, true, (60977/500000)⟩⟩, ⟨.polynomial 92, [70, 105, 10, 106, 54, 72, 83], ⟨689, true, (113/500)⟩⟩, ⟨.polynomial 59, [67, 114, 109, 30, 72, 21, 82], ⟨56, true, (182067/1000000)⟩⟩]
def state71 : List Endpoint := [⟨56, true, (182067/1000000)⟩, ⟨689, true, (113/500)⟩, ⟨369, true, (60977/500000)⟩, ⟨567, true, (40899/250000)⟩, ⟨138, true, (267847/1000000)⟩, ⟨46, true, (26957/250000)⟩, ⟨279, true, (178793/1000000)⟩, ⟨129, true, (58103/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 93, [99, 27, 51, 7, 17, 6, 86], ⟨178, true, (26119/250000)⟩⟩, ⟨.polynomial 24, [32, 104, 27, 72, 30, 106, 64], ⟨258, true, (55927/200000)⟩⟩, ⟨.polynomial 60, [18, 103, 67, 25, 33, 57, 89], ⟨356, true, (192861/1000000)⟩⟩, ⟨.polynomial 61, [117, 20, 22, 17, 39, 68, 66], ⟨58, true, (11587/31250)⟩⟩, ⟨.polynomial 98, [43, 103, 39, 36, 119, 13, 89], ⟨47, true, (232237/1000000)⟩⟩, ⟨.polynomial 63, [24, 54, 1, 106, 41, 64, 96], ⟨168, true, (52921/250000)⟩⟩, ⟨.polynomial 76, [109, 28, 24, 107, 115, 67, 52], ⟨234, true, (133631/1000000)⟩⟩, ⟨.polynomial 77, [26, 29, 5, 108, 116, 66, 53], ⟨235, true, (27687/125000)⟩⟩]
def state72 : List Endpoint := [⟨235, true, (27687/125000)⟩, ⟨234, true, (133631/1000000)⟩, ⟨168, true, (52921/250000)⟩, ⟨47, true, (232237/1000000)⟩, ⟨58, true, (11587/31250)⟩, ⟨356, true, (192861/1000000)⟩, ⟨258, true, (55927/200000)⟩, ⟨178, true, (26119/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨235, true, (27687/125000)⟩, ⟨234, true, (133631/1000000)⟩, ⟨168, true, (52921/250000)⟩, ⟨47, true, (232237/1000000)⟩, ⟨58, true, (11587/31250)⟩, ⟨356, true, (192861/1000000)⟩, ⟨258, true, (55927/200000)⟩, ⟨178, true, (26119/250000)⟩, ⟨56, true, (182067/1000000)⟩, ⟨689, true, (113/500)⟩, ⟨369, true, (60977/500000)⟩, ⟨567, true, (40899/250000)⟩, ⟨138, true, (267847/1000000)⟩, ⟨46, true, (26957/250000)⟩, ⟨279, true, (178793/1000000)⟩, ⟨129, true, (58103/500000)⟩, ⟨579, true, (122569/1000000)⟩, ⟨457, true, (177923/1000000)⟩, ⟨246, true, (128749/1000000)⟩, ⟨139, true, (148827/1000000)⟩, ⟨189, true, (77307/500000)⟩, ⟨14, true, (155541/500000)⟩, ⟨578, true, (37493/200000)⟩, ⟨148, true, (3937/25000)⟩, ⟨248, true, (115831/1000000)⟩, ⟨269, true, (88939/500000)⟩, ⟨268, true, (134517/1000000)⟩, ⟨126, true, (192567/1000000)⟩, ⟨236, true, (108773/1000000)⟩, ⟨26, true, (5783/50000)⟩, ⟨278, true, (388909/1000000)⟩, ⟨15, true, (342487/1000000)⟩, ⟨38, true, (19959/62500)⟩, ⟨34, true, (179287/500000)⟩, ⟨25, true, (192393/500000)⟩, ⟨17, true, (156487/1000000)⟩, ⟨367, true, (59949/500000)⟩, ⟨27, true, (181917/1000000)⟩, ⟨569, false, (482929/1000000)⟩, ⟨167, false, (216513/1000000)⟩, ⟨16, true, (156197/1000000)⟩, ⟨478, true, (24259/200000)⟩, ⟨137, false, (186667/500000)⟩, ⟨468, true, (27311/250000)⟩, ⟨167, true, (140821/1000000)⟩, ⟨156, true, (82149/200000)⟩, ⟨467, true, (49239/250000)⟩, ⟨146, true, (133589/500000)⟩, ⟨368, true, (4167/31250)⟩, ⟨134, false, (640991/1000000)⟩, ⟨678, true, (81643/500000)⟩, ⟨145, true, (359009/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 30, 31, 32, 36, 43, 44, 46, 47, 50, 51, 52, 53, 55, 57, 59, 60, 62, 66, 67, 68, 69, 70, 71, 72, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 78, [33, 71, 78, 35, 87, 72, 42], ⟨45, true, (68259/250000)⟩⟩, ⟨.polynomial 99, [82, 70, 26, 72, 81, 45, 39], ⟨127, true, (254533/1000000)⟩⟩, ⟨.polynomial 80, [80, 4, 53, 50, 77, 45, 51], ⟨568, true, (102871/500000)⟩⟩, ⟨.polynomial 100, [37, 10, 34, 33, 91, 25, 61], ⟨78, true, (228361/1000000)⟩⟩, ⟨.polynomial 28, [33, 17, 22], ⟨24, true, (352237/1000000)⟩⟩, ⟨.polynomial 29, [34, 13, 86], ⟨25, true, (390727/1000000)⟩⟩, ⟨.polynomial 95, [34, 85, 42], ⟨237, true, (321671/1000000)⟩⟩, ⟨.polynomial 65, [25, 34, 54], ⟨124, true, (294247/500000)⟩⟩]
def state73 : List Endpoint := [⟨124, true, (294247/500000)⟩, ⟨237, true, (321671/1000000)⟩, ⟨25, true, (390727/1000000)⟩, ⟨24, true, (352237/1000000)⟩, ⟨78, true, (228361/1000000)⟩, ⟨568, true, (102871/500000)⟩, ⟨127, true, (254533/1000000)⟩, ⟨45, true, (68259/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 33, [26, 87, 54], ⟨247, true, (83741/200000)⟩⟩, ⟨.polynomial 104, [90, 36, 54], ⟨125, true, (87039/125000)⟩⟩, ⟨.polynomial 34, [91, 89, 21], ⟨257, true, (87399/250000)⟩⟩, ⟨.polynomial 35, [68, 25, 27], ⟨257, false, (451627/1000000)⟩⟩, ⟨.polynomial 35, [1, 69, 28], ⟨279, false, (35103/125000)⟩⟩, ⟨.polynomial 81, [92, 39, 63], ⟨278, true, (390803/1000000)⟩⟩, ⟨.polynomial 36, [31, 86, 85], ⟨145, true, (363923/1000000)⟩⟩, ⟨.polynomial 37, [86, 37, 22], ⟨158, true, (384941/1000000)⟩⟩]
def state74 : List Endpoint := [⟨158, true, (384941/1000000)⟩, ⟨145, true, (363923/1000000)⟩, ⟨278, true, (390803/1000000)⟩, ⟨279, false, (35103/125000)⟩, ⟨257, false, (451627/1000000)⟩, ⟨257, true, (87399/250000)⟩, ⟨125, true, (87039/125000)⟩, ⟨247, true, (83741/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 38, [27, 32, 84], ⟨569, true, (75833/200000)⟩⟩, ⟨.polynomial 105, [54, 4], ⟨29, true, (65989/500000)⟩⟩, ⟨.polynomial 82, [20, 57], ⟨678, true, (83441/500000)⟩⟩, ⟨.polynomial 40, [4], ⟨134, false, (636077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 38, 33, 49, 52, 102, 96], ⟨368, true, (67617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 47, 104, 50, 42, 13, 44], ⟨146, true, (136289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 48, 105, 51, 25, 13, 63], ⟨467, true, (201977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [88, 49, 106, 52, 54, 13, 7], ⟨156, true, (207069/500000)⟩⟩]
def state75 : List Endpoint := [⟨156, true, (207069/500000)⟩, ⟨467, true, (201977/1000000)⟩, ⟨146, true, (136289/500000)⟩, ⟨368, true, (67617/500000)⟩, ⟨134, false, (636077/1000000)⟩, ⟨678, true, (83441/500000)⟩, ⟨29, true, (65989/500000)⟩, ⟨569, true, (75833/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [89, 50, 107, 53, 59, 22, 31], ⟨167, true, (144173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [88, 99, 65, 111, 24, 103, 10], ⟨456, true, (178453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 5, 109, 112, 110, 45, 46], ⟨169, true, (56207/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [85, 3, 54, 108, 28, 105, 104], ⟨346, true, (163459/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [86, 4, 55, 109, 52, 101, 51], ⟨468, true, (11149/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [87, 100, 27, 18, 87], ⟨127, false, (393059/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [88, 101, 28, 19, 54, 103, 53], ⟨478, true, (30629/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [89, 102, 29, 20, 37, 15], ⟨578, true, (1201/6250)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (1201/6250)⟩, ⟨478, true, (30629/250000)⟩, ⟨127, false, (393059/1000000)⟩, ⟨468, true, (11149/100000)⟩, ⟨346, true, (163459/1000000)⟩, ⟨169, true, (56207/500000)⟩, ⟨456, true, (178453/1000000)⟩, ⟨167, true, (144173/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨578, true, (1201/6250)⟩, ⟨478, true, (30629/250000)⟩, ⟨127, false, (393059/1000000)⟩, ⟨468, true, (11149/100000)⟩, ⟨346, true, (163459/1000000)⟩, ⟨169, true, (56207/500000)⟩, ⟨456, true, (178453/1000000)⟩, ⟨167, true, (144173/1000000)⟩, ⟨156, true, (207069/500000)⟩, ⟨467, true, (201977/1000000)⟩, ⟨146, true, (136289/500000)⟩, ⟨368, true, (67617/500000)⟩, ⟨134, false, (636077/1000000)⟩, ⟨678, true, (83441/500000)⟩, ⟨29, true, (65989/500000)⟩, ⟨569, true, (75833/200000)⟩, ⟨158, true, (384941/1000000)⟩, ⟨145, true, (363923/1000000)⟩, ⟨278, true, (390803/1000000)⟩, ⟨257, false, (451627/1000000)⟩, ⟨257, true, (87399/250000)⟩, ⟨125, true, (87039/125000)⟩, ⟨237, true, (321671/1000000)⟩, ⟨25, true, (390727/1000000)⟩, ⟨24, true, (352237/1000000)⟩, ⟨78, true, (228361/1000000)⟩, ⟨568, true, (102871/500000)⟩, ⟨127, true, (254533/1000000)⟩, ⟨235, true, (27687/125000)⟩, ⟨234, true, (133631/1000000)⟩, ⟨168, true, (52921/250000)⟩, ⟨58, true, (11587/31250)⟩, ⟨356, true, (192861/1000000)⟩, ⟨258, true, (55927/200000)⟩, ⟨178, true, (26119/250000)⟩, ⟨56, true, (182067/1000000)⟩, ⟨689, true, (113/500)⟩, ⟨369, true, (60977/500000)⟩, ⟨567, true, (40899/250000)⟩, ⟨138, true, (267847/1000000)⟩, ⟨279, true, (178793/1000000)⟩, ⟨129, true, (58103/500000)⟩, ⟨579, true, (122569/1000000)⟩, ⟨457, true, (177923/1000000)⟩, ⟨246, true, (128749/1000000)⟩, ⟨148, true, (3937/25000)⟩, ⟨15, true, (342487/1000000)⟩, ⟨17, true, (156487/1000000)⟩, ⟨27, true, (181917/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 55, 63, 67, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [19, 38, 75, 77, 23, 48], ⟨26, true, (737/6250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [20, 39, 76, 78, 63, 82], ⟨56, false, (386677/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [21, 40, 77, 79, 86, 48, 49], ⟨16, true, (19681/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [22, 41, 78, 80, 31, 25], ⟨236, true, (2237/20000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [23, 42, 79, 81, 25, 31], ⟨126, true, (979/5000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [24, 43, 80, 82, 38, 23], ⟨268, true, (69029/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [25, 44, 81, 83, 82, 46], ⟨269, true, (179727/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [26, 45, 82, 84, 64, 24, 75], ⟨146, false, (16857/40000)⟩⟩]
def state77 : List Endpoint := [⟨146, false, (16857/40000)⟩, ⟨269, true, (179727/1000000)⟩, ⟨268, true, (69029/500000)⟩, ⟨126, true, (979/5000)⟩, ⟨236, true, (2237/20000)⟩, ⟨16, true, (19681/125000)⟩, ⟨56, false, (386677/1000000)⟩, ⟨26, true, (737/6250)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [27, 46, 83, 85, 10, 75], ⟨167, false, (21203/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [28, 47, 84, 86, 62, 25, 43], ⟨168, false, (3143/8000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [64, 25, 3, 87, 65, 76], ⟨156, false, (1043/2000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [65, 26, 4, 88, 65], ⟨569, false, (240131/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 79, 80, 55, 36, 35, 96], ⟨27, true, (185071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [63, 80, 81, 56, 17, 45, 83], ⟨367, true, (24231/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 78, 56, 52, 60, 11, 94], ⟨17, true, (157759/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 79, 57, 53, 91, 8], ⟨279, true, (180257/1000000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (180257/1000000)⟩, ⟨17, true, (157759/1000000)⟩, ⟨367, true, (24231/200000)⟩, ⟨27, true, (185071/1000000)⟩, ⟨569, false, (240131/500000)⟩, ⟨156, false, (1043/2000)⟩, ⟨168, false, (3143/8000)⟩, ⟨167, false, (21203/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [4, 80, 58, 54, 4], ⟨567, false, (264693/1000000)⟩⟩, ⟨.polynomial 42, [16, 52, 94], ⟨25, true, (392987/1000000)⟩⟩, ⟨.polynomial 43, [100, 15, 88], ⟨13, true, (42931/125000)⟩⟩, ⟨.polynomial 44, [101, 98, 30], ⟨38, true, (160617/500000)⟩⟩, ⟨.polynomial 45, [101, 5, 87], ⟨15, true, (343759/1000000)⟩⟩, ⟨.polynomial 46, [17, 16, 91], ⟨123, true, (8013/20000)⟩⟩, ⟨.polynomial 67, [18, 97, 8], ⟨237, true, (65201/200000)⟩⟩, ⟨.polynomial 106, [19, 16, 60], ⟨239, true, (413531/1000000)⟩⟩]
def state79 : List Endpoint := [⟨239, true, (413531/1000000)⟩, ⟨237, true, (65201/200000)⟩, ⟨123, true, (8013/20000)⟩, ⟨15, true, (343759/1000000)⟩, ⟨38, true, (160617/500000)⟩, ⟨13, true, (42931/125000)⟩, ⟨25, true, (392987/1000000)⟩, ⟨567, false, (264693/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [68, 19, 34], ⟨124, true, (597127/1000000)⟩⟩, ⟨.polynomial 47, [69, 100, 34], ⟨247, true, (211863/500000)⟩⟩, ⟨.polynomial 101, [103, 21, 34], ⟨125, true, (351469/500000)⟩⟩, ⟨.polynomial 2, [81, 11, 69], ⟨257, false, (450163/1000000)⟩⟩, ⟨.polynomial 49, [23, 22, 58], ⟨128, true, (272771/500000)⟩⟩, ⟨.polynomial 50, [104, 23, 42], ⟨278, true, (19897/50000)⟩⟩, ⟨.polynomial 84, [24, 23, 66], ⟨289, true, (108757/200000)⟩⟩, ⟨.polynomial 52, [98, 31, 65], ⟨158, true, (97409/250000)⟩⟩]
def state80 : List Endpoint := [⟨158, true, (97409/250000)⟩, ⟨289, true, (108757/200000)⟩, ⟨278, true, (19897/50000)⟩, ⟨128, true, (272771/500000)⟩, ⟨257, false, (450163/1000000)⟩, ⟨125, true, (351469/500000)⟩, ⟨247, true, (211863/500000)⟩, ⟨124, true, (597127/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 69, [14, 107, 19, 109, 4], ⟨26, true, (59711/500000)⟩⟩, ⟨.polynomial 85, [61, 108, 10, 110, 5], ⟨236, true, (113109/1000000)⟩⟩, ⟨.polynomial 5, [7, 109, 111, 61, 6], ⟨126, true, (39561/200000)⟩⟩, ⟨.polynomial 70, [112, 5, 68, 110, 7], ⟨268, true, (139981/1000000)⟩⟩, ⟨.polynomial 6, [113, 20, 112, 111, 8], ⟨269, true, (90307/500000)⟩⟩, ⟨.polynomial 54, [111, 76, 109, 108, 49], ⟨358, true, (129449/1000000)⟩⟩, ⟨.polynomial 71, [67, 83, 13, 110, 50], ⟨248, true, (120389/1000000)⟩⟩, ⟨.polynomial 11, [112, 108, 111, 56, 91], ⟨148, true, (39613/250000)⟩⟩]
def state81 : List Endpoint := [⟨148, true, (39613/250000)⟩, ⟨248, true, (120389/1000000)⟩, ⟨358, true, (129449/1000000)⟩, ⟨269, true, (90307/500000)⟩, ⟨268, true, (139981/1000000)⟩, ⟨126, true, (39561/200000)⟩, ⟨236, true, (113109/1000000)⟩, ⟨26, true, (59711/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨148, true, (39613/250000)⟩, ⟨248, true, (120389/1000000)⟩, ⟨358, true, (129449/1000000)⟩, ⟨269, true, (90307/500000)⟩, ⟨268, true, (139981/1000000)⟩, ⟨126, true, (39561/200000)⟩, ⟨236, true, (113109/1000000)⟩, ⟨26, true, (59711/500000)⟩, ⟨158, true, (97409/250000)⟩, ⟨289, true, (108757/200000)⟩, ⟨278, true, (19897/50000)⟩, ⟨128, true, (272771/500000)⟩, ⟨125, true, (351469/500000)⟩, ⟨247, true, (211863/500000)⟩, ⟨124, true, (597127/1000000)⟩, ⟨239, true, (413531/1000000)⟩, ⟨123, true, (8013/20000)⟩, ⟨15, true, (343759/1000000)⟩, ⟨38, true, (160617/500000)⟩, ⟨13, true, (42931/125000)⟩, ⟨25, true, (392987/1000000)⟩, ⟨567, false, (264693/1000000)⟩, ⟨279, true, (180257/1000000)⟩, ⟨17, true, (157759/1000000)⟩, ⟨367, true, (24231/200000)⟩, ⟨27, true, (185071/1000000)⟩, ⟨569, false, (240131/500000)⟩, ⟨156, false, (1043/2000)⟩, ⟨168, false, (3143/8000)⟩, ⟨167, false, (21203/100000)⟩, ⟨146, false, (16857/40000)⟩, ⟨16, true, (19681/125000)⟩, ⟨56, false, (386677/1000000)⟩, ⟨478, true, (30629/250000)⟩, ⟨127, false, (393059/1000000)⟩, ⟨468, true, (11149/100000)⟩, ⟨346, true, (163459/1000000)⟩, ⟨169, true, (56207/500000)⟩, ⟨456, true, (178453/1000000)⟩, ⟨167, true, (144173/1000000)⟩, ⟨156, true, (207069/500000)⟩, ⟨467, true, (201977/1000000)⟩, ⟨146, true, (136289/500000)⟩, ⟨368, true, (67617/500000)⟩, ⟨134, false, (636077/1000000)⟩, ⟨678, true, (83441/500000)⟩, ⟨29, true, (65989/500000)⟩, ⟨145, true, (363923/1000000)⟩, ⟨257, true, (87399/250000)⟩, ⟨78, true, (228361/1000000)⟩, ⟨568, true, (102871/500000)⟩, ⟨234, true, (133631/1000000)⟩, ⟨168, true, (52921/250000)⟩, ⟨58, true, (11587/31250)⟩, ⟨258, true, (55927/200000)⟩, ⟨178, true, (26119/250000)⟩, ⟨129, true, (58103/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 60, 65, 66, 69, 70, 71, 73, 74, 81, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 86, [12, 76, 54, 47, 57], ⟨245, true, (101133/500000)⟩⟩, ⟨.polynomial 72, [49, 9, 55, 75, 63], ⟨578, true, (48531/250000)⟩⟩, ⟨.polynomial 13, [21, 49, 19, 82, 61], ⟨14, true, (157077/500000)⟩⟩, ⟨.polynomial 73, [17, 75, 59, 78, 37], ⟨149, true, (84389/500000)⟩⟩, ⟨.polynomial 88, [15, 76, 60, 59, 38], ⟨189, true, (79983/500000)⟩⟩, ⟨.polynomial 107, [85, 44, 82, 80, 35], ⟨137, true, (170167/1000000)⟩⟩, ⟨.polynomial 89, [86, 43, 83, 2, 36], ⟨139, true, (6157/40000)⟩⟩, ⟨.polynomial 74, [91, 48, 89, 45, 28], ⟨246, true, (4177/31250)⟩⟩]
def state82 : List Endpoint := [⟨246, true, (4177/31250)⟩, ⟨139, true, (6157/40000)⟩, ⟨137, true, (170167/1000000)⟩, ⟨189, true, (79983/500000)⟩, ⟨149, true, (84389/500000)⟩, ⟨14, true, (157077/500000)⟩, ⟨578, true, (48531/250000)⟩, ⟨245, true, (101133/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 108, [44, 48, 85, 46, 38], ⟨356, true, (200013/1000000)⟩⟩, ⟨.polynomial 16, [22, 83, 57, 84, 43], ⟨457, true, (45743/250000)⟩⟩, ⟨.polynomial 96, [58, 82, 32, 84, 44], ⟨579, true, (62683/500000)⟩⟩, ⟨.polynomial 18, [57, 84, 98, 94, 76], ⟨129, true, (116389/1000000)⟩⟩, ⟨.polynomial 19, [95, 83, 15, 1, 38], ⟨279, true, (5673/31250)⟩⟩, ⟨.polynomial 102, [27, 99, 13, 20, 14, 44, 73], ⟨46, true, (111291/1000000)⟩⟩, ⟨.polynomial 75, [92, 100, 22, 103, 16, 45, 46], ⟨138, true, (68453/250000)⟩⟩, ⟨.polynomial 91, [99, 64, 97, 68, 63, 101, 83], ⟨567, true, (167177/1000000)⟩⟩]
def state83 : List Endpoint := [⟨567, true, (167177/1000000)⟩, ⟨138, true, (68453/250000)⟩, ⟨46, true, (111291/1000000)⟩, ⟨279, true, (5673/31250)⟩, ⟨129, true, (116389/1000000)⟩, ⟨579, true, (62683/500000)⟩, ⟨457, true, (45743/250000)⟩, ⟨356, true, (200013/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 92, [68, 99, 11, 100, 53, 70, 78], ⟨689, true, (11561/50000)⟩⟩, ⟨.polynomial 59, [67, 108, 103, 29, 70, 22, 77], ⟨56, true, (94033/500000)⟩⟩, ⟨.polynomial 109, [99, 6, 65, 33, 98, 101, 81], ⟨135, true, (267221/500000)⟩⟩, ⟨.polynomial 93, [94, 28, 52, 7, 19, 6, 82], ⟨178, true, (3337/31250)⟩⟩, ⟨.polynomial 24, [32, 99, 28, 71, 31, 101, 64], ⟨258, true, (290559/1000000)⟩⟩, ⟨.polynomial 61, [111, 21, 23, 18, 39, 68, 65], ⟨58, true, (379669/1000000)⟩⟩, ⟨.polynomial 98, [42, 97, 39, 35, 113, 12, 84], ⟨47, true, (59601/250000)⟩⟩, ⟨.polynomial 110, [74, 97, 103, 71, 39, 13, 87], ⟨357, true, (272283/1000000)⟩⟩]
def state84 : List Endpoint := [⟨357, true, (272283/1000000)⟩, ⟨47, true, (59601/250000)⟩, ⟨58, true, (379669/1000000)⟩, ⟨258, true, (290559/1000000)⟩, ⟨178, true, (3337/31250)⟩, ⟨135, true, (267221/500000)⟩, ⟨56, true, (94033/500000)⟩, ⟨689, true, (11561/50000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 63, [26, 55, 2, 101, 42, 64, 91], ⟨168, true, (215319/1000000)⟩⟩, ⟨.polynomial 111, [76, 65, 106, 30, 24, 102, 55], ⟨235, true, (116963/500000)⟩⟩, ⟨.polynomial 76, [105, 31, 27, 103, 111, 68, 54], ⟨234, true, (27969/200000)⟩⟩, ⟨.polynomial 99, [111, 99, 30, 101, 110, 66, 53], ⟨127, true, (6533/25000)⟩⟩, ⟨.polynomial 80, [109, 3, 75, 71, 9, 63, 72], ⟨568, true, (26607/125000)⟩⟩, ⟨.polynomial 100, [49, 9, 46, 39, 120, 27, 91], ⟨78, true, (736/3125)⟩⟩, ⟨.polynomial 28, [37, 16, 22], ⟨24, true, (364377/1000000)⟩⟩, ⟨.polynomial 29, [38, 13, 115], ⟨25, true, (50061/125000)⟩⟩]
def state85 : List Endpoint := [⟨25, true, (50061/125000)⟩, ⟨24, true, (364377/1000000)⟩, ⟨78, true, (736/3125)⟩, ⟨568, true, (26607/125000)⟩, ⟨127, true, (6533/25000)⟩, ⟨234, true, (27969/200000)⟩, ⟨235, true, (116963/500000)⟩, ⟨168, true, (215319/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨25, true, (50061/125000)⟩, ⟨24, true, (364377/1000000)⟩, ⟨78, true, (736/3125)⟩, ⟨568, true, (26607/125000)⟩, ⟨127, true, (6533/25000)⟩, ⟨234, true, (27969/200000)⟩, ⟨235, true, (116963/500000)⟩, ⟨168, true, (215319/1000000)⟩, ⟨357, true, (272283/1000000)⟩, ⟨47, true, (59601/250000)⟩, ⟨58, true, (379669/1000000)⟩, ⟨258, true, (290559/1000000)⟩, ⟨178, true, (3337/31250)⟩, ⟨56, true, (94033/500000)⟩, ⟨689, true, (11561/50000)⟩, ⟨567, true, (167177/1000000)⟩, ⟨138, true, (68453/250000)⟩, ⟨46, true, (111291/1000000)⟩, ⟨279, true, (5673/31250)⟩, ⟨129, true, (116389/1000000)⟩, ⟨579, true, (62683/500000)⟩, ⟨457, true, (45743/250000)⟩, ⟨356, true, (200013/1000000)⟩, ⟨246, true, (4177/31250)⟩, ⟨139, true, (6157/40000)⟩, ⟨137, true, (170167/1000000)⟩, ⟨189, true, (79983/500000)⟩, ⟨14, true, (157077/500000)⟩, ⟨578, true, (48531/250000)⟩, ⟨148, true, (39613/250000)⟩, ⟨248, true, (120389/1000000)⟩, ⟨268, true, (139981/1000000)⟩, ⟨126, true, (39561/200000)⟩, ⟨236, true, (113109/1000000)⟩, ⟨26, true, (59711/500000)⟩, ⟨15, true, (343759/1000000)⟩, ⟨38, true, (160617/500000)⟩, ⟨17, true, (157759/1000000)⟩, ⟨367, true, (24231/200000)⟩, ⟨27, true, (185071/1000000)⟩, ⟨156, false, (1043/2000)⟩, ⟨167, false, (21203/100000)⟩, ⟨478, true, (30629/250000)⟩, ⟨156, true, (207069/500000)⟩, ⟨467, true, (201977/1000000)⟩, ⟨146, true, (136289/500000)⟩, ⟨678, true, (83441/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 36, 37, 38, 39, 49, 50, 55, 56, 57, 59, 61, 65, 72, 73, 74, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 95, [33, 71, 38], ⟨237, true, (10227/31250)⟩⟩, ⟨.polynomial 65, [24, 33, 46], ⟨124, true, (604047/1000000)⟩⟩, ⟨.polynomial 33, [25, 73, 46], ⟨247, true, (428641/1000000)⟩⟩, ⟨.polynomial 104, [76, 35, 46], ⟨125, true, (704943/1000000)⟩⟩, ⟨.polynomial 34, [77, 75, 19], ⟨257, true, (353177/1000000)⟩⟩, ⟨.polynomial 35, [56, 23, 25], ⟨257, false, (446087/1000000)⟩⟩, ⟨.polynomial 35, [1, 57, 26], ⟨279, false, (137223/500000)⟩⟩, ⟨.polynomial 81, [78, 38, 53], ⟨278, true, (399863/1000000)⟩⟩]
def state86 : List Endpoint := [⟨278, true, (399863/1000000)⟩, ⟨279, false, (137223/500000)⟩, ⟨257, false, (446087/1000000)⟩, ⟨257, true, (353177/1000000)⟩, ⟨125, true, (704943/1000000)⟩, ⟨247, true, (428641/1000000)⟩, ⟨124, true, (604047/1000000)⟩, ⟨237, true, (10227/31250)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 112, [16, 33, 72], ⟨135, true, (10709/20000)⟩⟩, ⟨.polynomial 36, [30, 74, 73], ⟨145, true, (92243/250000)⟩⟩, ⟨.polynomial 37, [74, 38, 22], ⟨158, true, (98477/250000)⟩⟩, ⟨.polynomial 38, [26, 31, 72], ⟨569, true, (385543/1000000)⟩⟩, ⟨.polynomial 105, [51, 5], ⟨29, true, (6771/50000)⟩⟩, ⟨.polynomial 113, [3, 53], ⟨456, true, (180879/1000000)⟩⟩, ⟨.polynomial 82, [21, 55], ⟨678, true, (170691/1000000)⟩⟩, ⟨.polynomial 40, [5], ⟨134, false, (157757/250000)⟩⟩]
def state87 : List Endpoint := [⟨134, false, (157757/250000)⟩, ⟨678, true, (170691/1000000)⟩, ⟨456, true, (180879/1000000)⟩, ⟨29, true, (6771/50000)⟩, ⟨569, true, (385543/1000000)⟩, ⟨158, true, (98477/250000)⟩, ⟨145, true, (92243/250000)⟩, ⟨135, true, (10709/20000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 114, [7], ⟨345, false, (9291/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 40, 34, 51, 53, 91, 85], ⟨368, true, (34303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 49, 93, 52, 45, 16, 47], ⟨146, true, (139133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 50, 94, 53, 28, 16, 61], ⟨467, true, (103597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [78, 51, 95, 54, 55, 16, 9], ⟨156, true, (67/160)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 52, 96, 55, 58, 25, 33], ⟨167, true, (73767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [78, 4, 97, 100, 98, 46, 48], ⟨169, true, (114141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [75, 2, 55, 96, 28, 93, 92], ⟨346, true, (41657/250000)⟩⟩]
def state88 : List Endpoint := [⟨346, true, (41657/250000)⟩, ⟨169, true, (114141/1000000)⟩, ⟨167, true, (73767/500000)⟩, ⟨156, true, (67/160)⟩, ⟨467, true, (103597/500000)⟩, ⟨146, true, (139133/500000)⟩, ⟨368, true, (34303/250000)⟩, ⟨345, false, (9291/20000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [76, 88, 28, 19, 76], ⟨127, false, (194739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [77, 89, 29, 20, 55, 91, 54], ⟨478, true, (12371/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [78, 90, 30, 21, 37, 15], ⟨578, true, (39763/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [21, 42, 98, 100, 27, 66], ⟨26, true, (122077/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [22, 43, 99, 101, 87, 105], ⟨56, false, (38291/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [23, 44, 100, 102, 109, 64, 66], ⟨16, true, (158779/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [24, 45, 101, 103, 36, 29], ⟨236, true, (29249/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [25, 46, 102, 104, 27, 35], ⟨126, true, (100723/500000)⟩⟩]
def state89 : List Endpoint := [⟨126, true, (100723/500000)⟩, ⟨236, true, (29249/250000)⟩, ⟨16, true, (158779/1000000)⟩, ⟨56, false, (38291/100000)⟩, ⟨26, true, (122077/1000000)⟩, ⟨578, true, (39763/200000)⟩, ⟨478, true, (12371/100000)⟩, ⟨127, false, (194739/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [26, 47, 103, 105, 43, 24], ⟨268, true, (71969/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [27, 48, 104, 106, 105, 51], ⟨269, true, (182531/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [28, 49, 105, 107, 88, 24, 99], ⟨146, false, (414721/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [29, 50, 106, 108, 10, 99], ⟨167, false, (103847/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,8, false⟩, [30, 51, 107, 109, 86, 25, 48], ⟨168, false, (19249/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [88, 25, 3, 110, 89, 100], ⟨156, false, (518389/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [89, 26, 4, 111, 89], ⟨569, false, (238729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [87, 103, 104, 60, 40, 39, 119], ⟨27, true, (188691/1000000)⟩⟩]
def state90 : List Endpoint := [⟨27, true, (188691/1000000)⟩, ⟨569, false, (238729/500000)⟩, ⟨156, false, (518389/1000000)⟩, ⟨168, false, (19249/50000)⟩, ⟨167, false, (103847/500000)⟩, ⟨146, false, (414721/1000000)⟩, ⟨269, true, (182531/1000000)⟩, ⟨268, true, (71969/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨27, true, (188691/1000000)⟩, ⟨569, false, (238729/500000)⟩, ⟨156, false, (518389/1000000)⟩, ⟨168, false, (19249/50000)⟩, ⟨167, false, (103847/500000)⟩, ⟨146, false, (414721/1000000)⟩, ⟨269, true, (182531/1000000)⟩, ⟨268, true, (71969/500000)⟩, ⟨126, true, (100723/500000)⟩, ⟨236, true, (29249/250000)⟩, ⟨16, true, (158779/1000000)⟩, ⟨56, false, (38291/100000)⟩, ⟨26, true, (122077/1000000)⟩, ⟨578, true, (39763/200000)⟩, ⟨478, true, (12371/100000)⟩, ⟨127, false, (194739/500000)⟩, ⟨346, true, (41657/250000)⟩, ⟨169, true, (114141/1000000)⟩, ⟨167, true, (73767/500000)⟩, ⟨156, true, (67/160)⟩, ⟨467, true, (103597/500000)⟩, ⟨146, true, (139133/500000)⟩, ⟨368, true, (34303/250000)⟩, ⟨345, false, (9291/20000)⟩, ⟨134, false, (157757/250000)⟩, ⟨678, true, (170691/1000000)⟩, ⟨456, true, (180879/1000000)⟩, ⟨29, true, (6771/50000)⟩, ⟨145, true, (92243/250000)⟩, ⟨135, true, (10709/20000)⟩, ⟨257, true, (353177/1000000)⟩, ⟨78, true, (736/3125)⟩, ⟨568, true, (26607/125000)⟩, ⟨127, true, (6533/25000)⟩, ⟨234, true, (27969/200000)⟩, ⟨235, true, (116963/500000)⟩, ⟨168, true, (215319/1000000)⟩, ⟨58, true, (379669/1000000)⟩, ⟨258, true, (290559/1000000)⟩, ⟨178, true, (3337/31250)⟩, ⟨56, true, (94033/500000)⟩, ⟨689, true, (11561/50000)⟩, ⟨567, true, (167177/1000000)⟩, ⟨138, true, (68453/250000)⟩, ⟨129, true, (116389/1000000)⟩, ⟨579, true, (62683/500000)⟩, ⟨457, true, (45743/250000)⟩, ⟨356, true, (200013/1000000)⟩, ⟨246, true, (4177/31250)⟩, ⟨148, true, (39613/250000)⟩, ⟨15, true, (343759/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 35, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 69, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [52, 67, 68, 46, 16, 47, 70], ⟨367, true, (122861/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 65, 46, 43, 51, 11, 80], ⟨17, true, (79557/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 66, 47, 44, 77, 8], ⟨279, true, (36621/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [4, 67, 48, 45, 4], ⟨567, false, (64773/250000)⟩⟩, ⟨.polynomial 42, [16, 44, 80], ⟨25, true, (403143/1000000)⟩⟩, ⟨.polynomial 43, [86, 15, 75], ⟨13, true, (344779/1000000)⟩⟩, ⟨.polynomial 44, [87, 84, 28], ⟨38, true, (80803/250000)⟩⟩, ⟨.polynomial 45, [87, 5, 74], ⟨15, true, (172557/500000)⟩⟩]
def state91 : List Endpoint := [⟨15, true, (172557/500000)⟩, ⟨38, true, (80803/250000)⟩, ⟨13, true, (344779/1000000)⟩, ⟨25, true, (403143/1000000)⟩, ⟨567, false, (64773/250000)⟩, ⟨279, true, (36621/200000)⟩, ⟨17, true, (79557/500000)⟩, ⟨367, true, (122861/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 46, [17, 16, 78], ⟨123, true, (205721/500000)⟩⟩, ⟨.polynomial 67, [18, 83, 8], ⟨237, true, (332857/1000000)⟩⟩, ⟨.polynomial 68, [58, 18, 31], ⟨124, true, (9584/15625)⟩⟩, ⟨.polynomial 47, [59, 85, 31], ⟨247, true, (216929/500000)⟩⟩, ⟨.polynomial 101, [88, 20, 31], ⟨125, true, (178299/250000)⟩⟩, ⟨.polynomial 2, [68, 10, 58], ⟨257, false, (222259/500000)⟩⟩, ⟨.polynomial 49, [22, 21, 50], ⟨128, true, (560703/1000000)⟩⟩, ⟨.polynomial 50, [89, 22, 40], ⟨278, true, (407629/1000000)⟩⟩]
def state92 : List Endpoint := [⟨278, true, (407629/1000000)⟩, ⟨128, true, (560703/1000000)⟩, ⟨257, false, (222259/500000)⟩, ⟨125, true, (178299/250000)⟩, ⟨247, true, (216929/500000)⟩, ⟨124, true, (9584/15625)⟩, ⟨237, true, (332857/1000000)⟩, ⟨123, true, (205721/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 84, [23, 22, 57], ⟨289, true, (557689/1000000)⟩⟩, ⟨.polynomial 52, [84, 30, 56], ⟨158, true, (398599/1000000)⟩⟩, ⟨.polynomial 69, [13, 92, 18, 94, 4], ⟨26, true, (6191/50000)⟩⟩, ⟨.polynomial 85, [54, 93, 9, 95, 5], ⟨236, true, (118579/1000000)⟩⟩, ⟨.polynomial 5, [7, 94, 96, 53, 6], ⟨126, true, (203883/1000000)⟩⟩, ⟨.polynomial 70, [97, 5, 59, 95, 7], ⟨268, true, (146071/1000000)⟩⟩, ⟨.polynomial 6, [98, 19, 97, 96, 8], ⟨269, true, (183503/1000000)⟩⟩, ⟨.polynomial 54, [96, 66, 94, 52, 47], ⟨358, true, (16563/125000)⟩⟩]
def state93 : List Endpoint := [⟨358, true, (16563/125000)⟩, ⟨269, true, (183503/1000000)⟩, ⟨268, true, (146071/1000000)⟩, ⟨126, true, (203883/1000000)⟩, ⟨236, true, (118579/1000000)⟩, ⟨26, true, (6191/50000)⟩, ⟨158, true, (398599/1000000)⟩, ⟨289, true, (557689/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 71, [58, 73, 13, 95, 48], ⟨248, true, (125513/1000000)⟩⟩, ⟨.polynomial 11, [97, 94, 96, 53, 48], ⟨148, true, (80717/500000)⟩⟩, ⟨.polynomial 86, [13, 95, 64, 54, 77], ⟨245, true, (210007/1000000)⟩⟩, ⟨.polynomial 72, [57, 9, 65, 94, 83], ⟨578, true, (100399/500000)⟩⟩, ⟨.polynomial 13, [22, 56, 20, 100, 81], ⟨14, true, (317369/1000000)⟩⟩, ⟨.polynomial 87, [62, 3, 14, 97, 87], ⟨178, true, (107623/1000000)⟩⟩, ⟨.polynomial 73, [19, 95, 74, 98, 45], ⟨149, true, (87127/500000)⟩⟩, ⟨.polynomial 88, [16, 96, 75, 1, 46], ⟨189, true, (83023/500000)⟩⟩]
def state94 : List Endpoint := [⟨189, true, (83023/500000)⟩, ⟨149, true, (87127/500000)⟩, ⟨178, true, (107623/1000000)⟩, ⟨14, true, (317369/1000000)⟩, ⟨578, true, (100399/500000)⟩, ⟨245, true, (210007/1000000)⟩, ⟨148, true, (80717/500000)⟩, ⟨248, true, (125513/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 107, [104, 50, 102, 100, 37], ⟨137, true, (176463/1000000)⟩⟩, ⟨.polynomial 89, [105, 50, 103, 2, 38], ⟨139, true, (159463/1000000)⟩⟩, ⟨.polynomial 74, [110, 54, 108, 60, 30], ⟨246, true, (139297/1000000)⟩⟩, ⟨.polynomial 108, [51, 54, 105, 61, 40], ⟨356, true, (26101/125000)⟩⟩, ⟨.polynomial 16, [24, 103, 66, 104, 51], ⟨457, true, (187929/1000000)⟩⟩, ⟨.polynomial 96, [67, 102, 34, 104, 52], ⟨579, true, (64027/500000)⟩⟩, ⟨.polynomial 18, [65, 104, 117, 113, 97], ⟨129, true, (58437/500000)⟩⟩, ⟨.polynomial 19, [114, 103, 16, 1, 40], ⟨279, true, (184393/1000000)⟩⟩]
def state95 : List Endpoint := [⟨279, true, (184393/1000000)⟩, ⟨129, true, (58437/500000)⟩, ⟨579, true, (64027/500000)⟩, ⟨457, true, (187929/1000000)⟩, ⟨356, true, (26101/125000)⟩, ⟨246, true, (139297/1000000)⟩, ⟨139, true, (159463/1000000)⟩, ⟨137, true, (176463/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨279, true, (184393/1000000)⟩, ⟨129, true, (58437/500000)⟩, ⟨579, true, (64027/500000)⟩, ⟨457, true, (187929/1000000)⟩, ⟨356, true, (26101/125000)⟩, ⟨246, true, (139297/1000000)⟩, ⟨139, true, (159463/1000000)⟩, ⟨137, true, (176463/1000000)⟩, ⟨189, true, (83023/500000)⟩, ⟨14, true, (317369/1000000)⟩, ⟨578, true, (100399/500000)⟩, ⟨245, true, (210007/1000000)⟩, ⟨148, true, (80717/500000)⟩, ⟨248, true, (125513/1000000)⟩, ⟨358, true, (16563/125000)⟩, ⟨269, true, (183503/1000000)⟩, ⟨268, true, (146071/1000000)⟩, ⟨126, true, (203883/1000000)⟩, ⟨236, true, (118579/1000000)⟩, ⟨26, true, (6191/50000)⟩, ⟨158, true, (398599/1000000)⟩, ⟨289, true, (557689/1000000)⟩, ⟨278, true, (407629/1000000)⟩, ⟨128, true, (560703/1000000)⟩, ⟨125, true, (178299/250000)⟩, ⟨247, true, (216929/500000)⟩, ⟨124, true, (9584/15625)⟩, ⟨123, true, (205721/500000)⟩, ⟨15, true, (172557/500000)⟩, ⟨38, true, (80803/250000)⟩, ⟨25, true, (403143/1000000)⟩, ⟨17, true, (79557/500000)⟩, ⟨367, true, (122861/1000000)⟩, ⟨27, true, (188691/1000000)⟩, ⟨569, false, (238729/500000)⟩, ⟨156, false, (518389/1000000)⟩, ⟨168, false, (19249/50000)⟩, ⟨167, false, (103847/500000)⟩, ⟨146, false, (414721/1000000)⟩, ⟨16, true, (158779/1000000)⟩, ⟨56, false, (38291/100000)⟩, ⟨478, true, (12371/100000)⟩, ⟨169, true, (114141/1000000)⟩, ⟨167, true, (73767/500000)⟩, ⟨156, true, (67/160)⟩, ⟨467, true, (103597/500000)⟩, ⟨146, true, (139133/500000)⟩, ⟨134, false, (157757/250000)⟩, ⟨678, true, (170691/1000000)⟩, ⟨145, true, (92243/250000)⟩, ⟨135, true, (10709/20000)⟩, ⟨257, true, (353177/1000000)⟩, ⟨78, true, (736/3125)⟩, ⟨568, true, (26607/125000)⟩, ⟨234, true, (27969/200000)⟩, ⟨168, true, (215319/1000000)⟩, ⟨58, true, (379669/1000000)⟩, ⟨258, true, (290559/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 35, 38, 39, 40, 41, 42, 43, 44, 45, 50, 51, 54, 57, 58, 59, 60, 61, 64, 65, 68, 69, 70, 71, 72, 74, 76, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 102, [26, 85, 12, 19, 13, 39, 61], ⟨46, true, (57761/500000)⟩⟩, ⟨.polynomial 75, [51, 86, 21, 89, 15, 40, 41], ⟨138, true, (281803/1000000)⟩⟩, ⟨.polynomial 91, [85, 54, 83, 58, 53, 87, 71], ⟨567, true, (42659/250000)⟩⟩, ⟨.polynomial 92, [58, 85, 11, 86, 45, 60, 66], ⟨689, true, (118493/500000)⟩⟩, ⟨.polynomial 59, [57, 94, 89, 28, 60, 21, 65], ⟨56, true, (38967/200000)⟩⟩, ⟨.polynomial 93, [80, 26, 46, 6, 17, 5, 69], ⟨178, true, (10963/100000)⟩⟩, ⟨.polynomial 24, [30, 84, 26, 60, 29, 86, 53], ⟨258, true, (151593/500000)⟩⟩, ⟨.polynomial 61, [96, 19, 21, 16, 36, 56, 54], ⟨58, true, (97783/250000)⟩⟩]
def state96 : List Endpoint := [⟨58, true, (97783/250000)⟩, ⟨258, true, (151593/500000)⟩, ⟨178, true, (10963/100000)⟩, ⟨56, true, (38967/200000)⟩, ⟨689, true, (118493/500000)⟩, ⟨567, true, (42659/250000)⟩, ⟨138, true, (281803/1000000)⟩, ⟨46, true, (57761/500000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 98, [38, 83, 36, 33, 98, 11, 71], ⟨47, true, (244957/1000000)⟩⟩, ⟨.polynomial 110, [63, 83, 88, 60, 36, 12, 74], ⟨357, true, (279309/1000000)⟩⟩, ⟨.polynomial 63, [24, 49, 2, 87, 39, 54, 78], ⟨168, true, (2749/12500)⟩⟩, ⟨.polynomial 111, [65, 55, 91, 28, 22, 88, 49], ⟨235, true, (124507/500000)⟩⟩, ⟨.polynomial 76, [90, 29, 25, 89, 96, 58, 48], ⟨234, true, (146793/1000000)⟩⟩, ⟨.polynomial 99, [96, 85, 28, 87, 95, 56, 47], ⟨127, true, (134151/500000)⟩⟩, ⟨.polynomial 100, [44, 8, 42, 36, 104, 24, 77], ⟨78, true, (12179/50000)⟩⟩, ⟨.polynomial 28, [34, 14, 20], ⟨24, true, (378639/1000000)⟩⟩]
def state97 : List Endpoint := [⟨24, true, (378639/1000000)⟩, ⟨78, true, (12179/50000)⟩, ⟨127, true, (134151/500000)⟩, ⟨234, true, (146793/1000000)⟩, ⟨235, true, (124507/500000)⟩, ⟨168, true, (2749/12500)⟩, ⟨357, true, (279309/1000000)⟩, ⟨47, true, (244957/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 29, [35, 11, 99], ⟨25, true, (82331/200000)⟩⟩, ⟨.polynomial 95, [35, 98, 49], ⟨237, true, (8361/25000)⟩⟩, ⟨.polynomial 65, [23, 35, 64], ⟨124, true, (310723/500000)⟩⟩, ⟨.polynomial 33, [24, 100, 64], ⟨247, true, (439491/1000000)⟩⟩, ⟨.polynomial 104, [103, 37, 64], ⟨125, true, (715633/1000000)⟩⟩, ⟨.polynomial 34, [104, 102, 18], ⟨257, true, (89159/250000)⟩⟩, ⟨.polynomial 35, [84, 22, 24], ⟨257, false, (220271/500000)⟩⟩, ⟨.polynomial 35, [1, 85, 25], ⟨279, false, (268299/1000000)⟩⟩]
def state98 : List Endpoint := [⟨279, false, (268299/1000000)⟩, ⟨257, false, (220271/500000)⟩, ⟨257, true, (89159/250000)⟩, ⟨125, true, (715633/1000000)⟩, ⟨247, true, (439491/1000000)⟩, ⟨124, true, (310723/500000)⟩, ⟨237, true, (8361/25000)⟩, ⟨25, true, (82331/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨279, false, (268299/1000000)⟩, ⟨257, false, (220271/500000)⟩, ⟨257, true, (89159/250000)⟩, ⟨125, true, (715633/1000000)⟩, ⟨247, true, (439491/1000000)⟩, ⟨124, true, (310723/500000)⟩, ⟨237, true, (8361/25000)⟩, ⟨25, true, (82331/200000)⟩, ⟨24, true, (378639/1000000)⟩, ⟨78, true, (12179/50000)⟩, ⟨127, true, (134151/500000)⟩, ⟨234, true, (146793/1000000)⟩, ⟨235, true, (124507/500000)⟩, ⟨168, true, (2749/12500)⟩, ⟨357, true, (279309/1000000)⟩, ⟨47, true, (244957/1000000)⟩, ⟨58, true, (97783/250000)⟩, ⟨258, true, (151593/500000)⟩, ⟨178, true, (10963/100000)⟩, ⟨56, true, (38967/200000)⟩, ⟨689, true, (118493/500000)⟩, ⟨567, true, (42659/250000)⟩, ⟨138, true, (281803/1000000)⟩, ⟨46, true, (57761/500000)⟩, ⟨279, true, (184393/1000000)⟩, ⟨129, true, (58437/500000)⟩, ⟨579, true, (64027/500000)⟩, ⟨457, true, (187929/1000000)⟩, ⟨356, true, (26101/125000)⟩, ⟨246, true, (139297/1000000)⟩, ⟨139, true, (159463/1000000)⟩, ⟨137, true, (176463/1000000)⟩, ⟨189, true, (83023/500000)⟩, ⟨14, true, (317369/1000000)⟩, ⟨578, true, (100399/500000)⟩, ⟨148, true, (80717/500000)⟩, ⟨248, true, (125513/1000000)⟩, ⟨268, true, (146071/1000000)⟩, ⟨126, true, (203883/1000000)⟩, ⟨26, true, (6191/50000)⟩, ⟨15, true, (172557/500000)⟩, ⟨38, true, (80803/250000)⟩, ⟨17, true, (79557/500000)⟩, ⟨27, true, (188691/1000000)⟩, ⟨156, false, (518389/1000000)⟩, ⟨167, false, (103847/500000)⟩, ⟨478, true, (12371/100000)⟩, ⟨678, true, (170691/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 41, 43, 52, 53, 55, 57, 59, 61, 65, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 81, [71, 37, 47], ⟨278, true, (204881/500000)⟩⟩, ⟨.polynomial 112, [15, 32, 65], ⟨135, true, (137193/250000)⟩⟩, ⟨.polynomial 36, [29, 67, 66], ⟨145, true, (373929/1000000)⟩⟩, ⟨.polynomial 37, [67, 37, 21], ⟨158, true, (100857/250000)⟩⟩, ⟨.polynomial 38, [25, 30, 65], ⟨569, true, (39169/100000)⟩⟩, ⟨.polynomial 105, [48, 5], ⟨29, true, (139203/1000000)⟩⟩, ⟨.polynomial 113, [3, 50], ⟨456, true, (92223/500000)⟩⟩, ⟨.polynomial 82, [20, 52], ⟨678, true, (17527/100000)⟩⟩]
def state99 : List Endpoint := [⟨678, true, (17527/100000)⟩, ⟨456, true, (92223/500000)⟩, ⟨29, true, (139203/1000000)⟩, ⟨569, true, (39169/100000)⟩, ⟨158, true, (100857/250000)⟩, ⟨145, true, (373929/1000000)⟩, ⟨135, true, (137193/250000)⟩, ⟨278, true, (204881/500000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 40, [5], ⟨134, false, (626071/1000000)⟩⟩, ⟨.polynomial 114, [7], ⟨345, false, (112807/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 39, 33, 49, 51, 84, 78], ⟨368, true, (5579/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 48, 86, 50, 44, 16, 46], ⟨146, true, (5713/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 49, 87, 51, 27, 16, 58], ⟨467, true, (21291/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [72, 50, 88, 52, 53, 16, 9], ⟨156, true, (106021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 51, 89, 53, 56, 24, 32], ⟨167, true, (30257/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [72, 4, 90, 93, 91, 45, 47], ⟨169, true, (58031/500000)⟩⟩]
def state100 : List Endpoint := [⟨169, true, (58031/500000)⟩, ⟨167, true, (30257/200000)⟩, ⟨156, true, (106021/250000)⟩, ⟨467, true, (21291/100000)⟩, ⟨146, true, (5713/20000)⟩, ⟨368, true, (5579/40000)⟩, ⟨345, false, (112807/250000)⟩, ⟨134, false, (626071/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [69, 2, 54, 89, 27, 86, 85], ⟨346, true, (170259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [70, 3, 55, 90, 53, 83, 52], ⟨468, true, (23423/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [71, 82, 28, 20, 71], ⟨127, false, (386019/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [72, 83, 29, 21, 55, 85, 54], ⟨478, true, (1966/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [73, 84, 30, 22, 37, 16], ⟨578, true, (102957/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [22, 42, 92, 94, 28, 64], ⟨26, true, (25347/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,1, true⟩, [23, 43, 93, 95, 102, 62, 64], ⟨16, true, (160179/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [24, 44, 94, 96, 35, 29], ⟨236, true, (123169/1000000)⟩⟩]
def state101 : List Endpoint := [⟨236, true, (123169/1000000)⟩, ⟨16, true, (160179/1000000)⟩, ⟨26, true, (25347/200000)⟩, ⟨578, true, (102957/500000)⟩, ⟨478, true, (1966/15625)⟩, ⟨127, false, (386019/1000000)⟩, ⟨468, true, (23423/200000)⟩, ⟨346, true, (170259/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [25, 45, 95, 97, 27, 34], ⟨126, true, (6491/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [26, 46, 96, 98, 42, 24], ⟨268, true, (30101/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [27, 47, 97, 99, 98, 50], ⟨269, true, (185431/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 4,1, true⟩, [28, 48, 98, 100, 82, 24, 92], ⟨146, false, (203931/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [80, 23, 1, 101, 81, 91], ⟨156, false, (51517/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [81, 24, 2, 102, 81], ⟨569, false, (237279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [79, 94, 95, 57, 38, 37, 110], ⟨27, true, (38579/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [80, 95, 96, 58, 14, 59, 98], ⟨367, true, (24983/200000)⟩⟩]
def state102 : List Endpoint := [⟨367, true, (24983/200000)⟩, ⟨27, true, (38579/200000)⟩, ⟨569, false, (237279/500000)⟩, ⟨156, false, (51517/100000)⟩, ⟨146, false, (203931/500000)⟩, ⟨269, true, (185431/1000000)⟩, ⟨268, true, (30101/200000)⟩, ⟨126, true, (6491/31250)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨367, true, (24983/200000)⟩, ⟨27, true, (38579/200000)⟩, ⟨569, false, (237279/500000)⟩, ⟨156, false, (51517/100000)⟩, ⟨146, false, (203931/500000)⟩, ⟨269, true, (185431/1000000)⟩, ⟨268, true, (30101/200000)⟩, ⟨126, true, (6491/31250)⟩, ⟨236, true, (123169/1000000)⟩, ⟨16, true, (160179/1000000)⟩, ⟨26, true, (25347/200000)⟩, ⟨578, true, (102957/500000)⟩, ⟨478, true, (1966/15625)⟩, ⟨127, false, (386019/1000000)⟩, ⟨468, true, (23423/200000)⟩, ⟨169, true, (58031/500000)⟩, ⟨167, true, (30257/200000)⟩, ⟨156, true, (106021/250000)⟩, ⟨467, true, (21291/100000)⟩, ⟨146, true, (5713/20000)⟩, ⟨368, true, (5579/40000)⟩, ⟨345, false, (112807/250000)⟩, ⟨134, false, (626071/1000000)⟩, ⟨678, true, (17527/100000)⟩, ⟨456, true, (92223/500000)⟩, ⟨29, true, (139203/1000000)⟩, ⟨145, true, (373929/1000000)⟩, ⟨135, true, (137193/250000)⟩, ⟨257, true, (89159/250000)⟩, ⟨78, true, (12179/50000)⟩, ⟨127, true, (134151/500000)⟩, ⟨234, true, (146793/1000000)⟩, ⟨235, true, (124507/500000)⟩, ⟨168, true, (2749/12500)⟩, ⟨58, true, (97783/250000)⟩, ⟨258, true, (151593/500000)⟩, ⟨178, true, (10963/100000)⟩, ⟨56, true, (38967/200000)⟩, ⟨689, true, (118493/500000)⟩, ⟨567, true, (42659/250000)⟩, ⟨138, true, (281803/1000000)⟩, ⟨129, true, (58437/500000)⟩, ⟨579, true, (64027/500000)⟩, ⟨246, true, (139297/1000000)⟩, ⟨148, true, (80717/500000)⟩, ⟨15, true, (172557/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 34, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 57, 58, 61, 67, 72, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 56, 42, 39, 45, 9, 70], ⟨17, true, (80267/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [3, 57, 43, 40, 68, 6], ⟨279, true, (4651/25000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,6, false⟩, [4, 58, 44, 41, 4], ⟨567, false, (3961/15625)⟩⟩, ⟨.polynomial 42, [13, 40, 71], ⟨25, true, (41457/100000)⟩⟩, ⟨.polynomial 43, [76, 13, 66], ⟨13, true, (346179/1000000)⟩⟩, ⟨.polynomial 44, [77, 74, 25], ⟨38, true, (13019/40000)⟩⟩, ⟨.polynomial 45, [77, 5, 65], ⟨15, true, (173267/500000)⟩⟩, ⟨.polynomial 46, [15, 14, 69], ⟨123, true, (423881/1000000)⟩⟩]
def state103 : List Endpoint := [⟨123, true, (423881/1000000)⟩, ⟨15, true, (173267/500000)⟩, ⟨38, true, (13019/40000)⟩, ⟨13, true, (346179/1000000)⟩, ⟨25, true, (41457/100000)⟩, ⟨567, false, (3961/15625)⟩, ⟨279, true, (4651/25000)⟩, ⟨17, true, (80267/500000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 67, [16, 74, 8], ⟨237, true, (85271/250000)⟩⟩, ⟨.polynomial 68, [52, 16, 28], ⟨124, true, (632659/1000000)⟩⟩, ⟨.polynomial 47, [53, 76, 28], ⟨247, true, (445207/1000000)⟩⟩, ⟨.polynomial 101, [79, 18, 28], ⟨125, true, (181199/250000)⟩⟩, ⟨.polynomial 2, [61, 10, 54], ⟨257, false, (87779/200000)⟩⟩, ⟨.polynomial 49, [20, 19, 46], ⟨128, true, (578137/1000000)⟩⟩, ⟨.polynomial 50, [80, 20, 37], ⟨278, true, (16751/40000)⟩⟩, ⟨.polynomial 84, [21, 20, 53], ⟨289, true, (286461/500000)⟩⟩]
def state104 : List Endpoint := [⟨289, true, (286461/500000)⟩, ⟨278, true, (16751/40000)⟩, ⟨128, true, (578137/1000000)⟩, ⟨257, false, (87779/200000)⟩, ⟨125, true, (181199/250000)⟩, ⟨247, true, (445207/1000000)⟩, ⟨124, true, (632659/1000000)⟩, ⟨237, true, (85271/250000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 52, [75, 27, 52], ⟨158, true, (12767/31250)⟩⟩, ⟨.polynomial 69, [13, 83, 18, 85, 4], ⟨26, true, (128719/1000000)⟩⟩, ⟨.polynomial 85, [50, 84, 9, 86, 5], ⟨236, true, (125039/1000000)⟩⟩, ⟨.polynomial 70, [87, 4, 54, 85, 6], ⟨268, true, (7649/50000)⟩⟩, ⟨.polynomial 6, [88, 18, 87, 86, 7], ⟨269, true, (46619/250000)⟩⟩, ⟨.polynomial 54, [86, 61, 84, 48, 43], ⟨358, true, (137109/1000000)⟩⟩, ⟨.polynomial 71, [53, 66, 12, 85, 44], ⟨248, true, (131829/1000000)⟩⟩, ⟨.polynomial 11, [87, 84, 86, 49, 44], ⟨148, true, (167221/1000000)⟩⟩]
def state105 : List Endpoint := [⟨148, true, (167221/1000000)⟩, ⟨248, true, (131829/1000000)⟩, ⟨358, true, (137109/1000000)⟩, ⟨269, true, (46619/250000)⟩, ⟨268, true, (7649/50000)⟩, ⟨236, true, (125039/1000000)⟩, ⟨26, true, (128719/1000000)⟩, ⟨158, true, (12767/31250)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 86, [12, 85, 59, 50, 70], ⟨245, true, (218769/1000000)⟩⟩, ⟨.polynomial 115, [52, 86, 3, 51, 71], ⟨345, true, (61903/500000)⟩⟩, ⟨.polynomial 13, [21, 52, 19, 90, 73], ⟨14, true, (513/1600)⟩⟩, ⟨.polynomial 87, [57, 3, 13, 87, 79], ⟨178, true, (11253/100000)⟩⟩, ⟨.polynomial 73, [18, 85, 69, 88, 41], ⟨149, true, (90289/500000)⟩⟩, ⟨.polynomial 88, [15, 86, 70, 1, 42], ⟨189, true, (34671/200000)⟩⟩, ⟨.polynomial 89, [94, 45, 92, 1, 34], ⟨139, true, (165647/1000000)⟩⟩, ⟨.polynomial 74, [99, 49, 97, 55, 28], ⟨246, true, (145773/1000000)⟩⟩]
def state106 : List Endpoint := [⟨246, true, (145773/1000000)⟩, ⟨139, true, (165647/1000000)⟩, ⟨189, true, (34671/200000)⟩, ⟨149, true, (90289/500000)⟩, ⟨178, true, (11253/100000)⟩, ⟨14, true, (513/1600)⟩, ⟨345, true, (61903/500000)⟩, ⟨245, true, (218769/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨246, true, (145773/1000000)⟩, ⟨139, true, (165647/1000000)⟩, ⟨189, true, (34671/200000)⟩, ⟨14, true, (513/1600)⟩, ⟨345, true, (61903/500000)⟩, ⟨245, true, (218769/1000000)⟩, ⟨148, true, (167221/1000000)⟩, ⟨248, true, (131829/1000000)⟩, ⟨358, true, (137109/1000000)⟩, ⟨269, true, (46619/250000)⟩, ⟨268, true, (7649/50000)⟩, ⟨236, true, (125039/1000000)⟩, ⟨26, true, (128719/1000000)⟩, ⟨158, true, (12767/31250)⟩, ⟨289, true, (286461/500000)⟩, ⟨128, true, (578137/1000000)⟩, ⟨125, true, (181199/250000)⟩, ⟨247, true, (445207/1000000)⟩, ⟨124, true, (632659/1000000)⟩, ⟨123, true, (423881/1000000)⟩, ⟨15, true, (173267/500000)⟩, ⟨38, true, (13019/40000)⟩, ⟨567, false, (3961/15625)⟩, ⟨279, true, (4651/25000)⟩, ⟨367, true, (24983/200000)⟩, ⟨569, false, (237279/500000)⟩, ⟨156, false, (51517/100000)⟩, ⟨146, false, (203931/500000)⟩, ⟨16, true, (160179/1000000)⟩, ⟨478, true, (1966/15625)⟩, ⟨127, false, (386019/1000000)⟩, ⟨468, true, (23423/200000)⟩, ⟨169, true, (58031/500000)⟩, ⟨167, true, (30257/200000)⟩, ⟨156, true, (106021/250000)⟩, ⟨134, false, (626071/1000000)⟩, ⟨678, true, (17527/100000)⟩, ⟨456, true, (92223/500000)⟩, ⟨29, true, (139203/1000000)⟩, ⟨145, true, (373929/1000000)⟩, ⟨257, true, (89159/250000)⟩, ⟨78, true, (12179/50000)⟩, ⟨234, true, (146793/1000000)⟩, ⟨235, true, (124507/500000)⟩, ⟨168, true, (2749/12500)⟩, ⟨58, true, (97783/250000)⟩, ⟨258, true, (151593/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 29, 30, 32, 34, 35, 36, 41, 44, 45, 46, 47, 48, 49, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 116, [66, 33, 64, 34, 22], ⟨126, true, (105539/500000)⟩⟩, ⟨.polynomial 117, [38, 45, 32, 35, 28], ⟨568, true, (110613/500000)⟩⟩, ⟨.polynomial 16, [19, 60, 42, 61, 32], ⟨457, true, (9659/50000)⟩⟩, ⟨.polynomial 96, [43, 59, 26, 61, 33], ⟨579, true, (130741/1000000)⟩⟩, ⟨.polynomial 18, [42, 61, 72, 69, 56], ⟨129, true, (117407/1000000)⟩⟩, ⟨.polynomial 19, [70, 60, 14, 1, 30], ⟨279, true, (93689/500000)⟩⟩, ⟨.polynomial 102, [24, 73, 12, 18, 13, 34, 53], ⟨46, true, (120903/1000000)⟩⟩, ⟨.polynomial 91, [73, 48, 71, 52, 47, 74, 61], ⟨567, true, (34937/200000)⟩⟩]
def state107 : List Endpoint := [⟨567, true, (34937/200000)⟩, ⟨46, true, (120903/1000000)⟩, ⟨279, true, (93689/500000)⟩, ⟨129, true, (117407/1000000)⟩, ⟨579, true, (130741/1000000)⟩, ⟨457, true, (9659/50000)⟩, ⟨568, true, (110613/500000)⟩, ⟨126, true, (105539/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 103, [69, 73, 40, 51, 9, 74, 57], ⟨369, true, (26051/200000)⟩⟩, ⟨.polynomial 92, [53, 74, 11, 75, 41, 55, 58], ⟨689, true, (122021/500000)⟩⟩, ⟨.polynomial 59, [8, 81, 77, 26, 55, 9, 57], ⟨56, true, (40637/200000)⟩⟩, ⟨.polynomial 93, [70, 25, 40, 6, 17, 5, 61], ⟨178, true, (7087/62500)⟩⟩, ⟨.polynomial 24, [28, 74, 25, 54, 27, 16, 47], ⟨258, true, (158891/500000)⟩⟩, ⟨.polynomial 61, [83, 19, 21, 16, 34, 52, 48], ⟨58, true, (406083/1000000)⟩⟩, ⟨.polynomial 110, [56, 72, 77, 54, 33, 11, 65], ⟨357, true, (286979/1000000)⟩⟩, ⟨.polynomial 118, [21, 55, 30, 12, 22, 73, 66], ⟨578, true, (209449/1000000)⟩⟩]
def state108 : List Endpoint := [⟨578, true, (209449/1000000)⟩, ⟨357, true, (286979/1000000)⟩, ⟨58, true, (406083/1000000)⟩, ⟨258, true, (158891/500000)⟩, ⟨178, true, (7087/62500)⟩, ⟨56, true, (40637/200000)⟩, ⟨689, true, (122021/500000)⟩, ⟨369, true, (26051/200000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨578, true, (209449/1000000)⟩, ⟨357, true, (286979/1000000)⟩, ⟨58, true, (406083/1000000)⟩, ⟨258, true, (158891/500000)⟩, ⟨178, true, (7087/62500)⟩, ⟨56, true, (40637/200000)⟩, ⟨689, true, (122021/500000)⟩, ⟨369, true, (26051/200000)⟩, ⟨567, true, (34937/200000)⟩, ⟨46, true, (120903/1000000)⟩, ⟨279, true, (93689/500000)⟩, ⟨579, true, (130741/1000000)⟩, ⟨457, true, (9659/50000)⟩, ⟨126, true, (105539/500000)⟩, ⟨246, true, (145773/1000000)⟩, ⟨345, true, (61903/500000)⟩, ⟨245, true, (218769/1000000)⟩, ⟨148, true, (167221/1000000)⟩, ⟨248, true, (131829/1000000)⟩, ⟨358, true, (137109/1000000)⟩, ⟨269, true, (46619/250000)⟩, ⟨268, true, (7649/50000)⟩, ⟨236, true, (125039/1000000)⟩, ⟨26, true, (128719/1000000)⟩, ⟨15, true, (173267/500000)⟩, ⟨38, true, (13019/40000)⟩, ⟨367, true, (24983/200000)⟩, ⟨569, false, (237279/500000)⟩, ⟨156, false, (51517/100000)⟩, ⟨146, false, (203931/500000)⟩, ⟨16, true, (160179/1000000)⟩, ⟨167, true, (30257/200000)⟩, ⟨156, true, (106021/250000)⟩, ⟨678, true, (17527/100000)⟩, ⟨234, true, (146793/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 36, 37, 40, 41, 42, 43, 44, 49, 50, 52, 58, 64, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 63, [19, 30, 2, 45, 25, 32, 37], ⟨168, true, (112811/500000)⟩⟩, ⟨.polynomial 111, [35, 33, 16, 14, 17, 46, 30], ⟨235, true, (266587/1000000)⟩⟩, ⟨.polynomial 99, [51, 42, 22, 44, 50, 33, 29], ⟨127, true, (27601/100000)⟩⟩, ⟨.polynomial 119, [27, 42, 33, 14, 8, 43, 31], ⟨79, true, (139887/1000000)⟩⟩, ⟨.polynomial 120, [27, 54, 25], ⟨28, true, (374699/1000000)⟩⟩, ⟨.polynomial 121, [57, 1, 16], ⟨59, true, (90907/250000)⟩⟩, ⟨.polynomial 64, [28, 19, 51], ⟨123, true, (429117/1000000)⟩⟩, ⟨.polynomial 95, [29, 54, 33], ⟨237, true, (171477/500000)⟩⟩]
def state109 : List Endpoint := [⟨237, true, (171477/500000)⟩, ⟨123, true, (429117/1000000)⟩, ⟨59, true, (90907/250000)⟩, ⟨28, true, (374699/1000000)⟩, ⟨79, true, (139887/1000000)⟩, ⟨127, true, (27601/100000)⟩, ⟨235, true, (266587/1000000)⟩, ⟨168, true, (112811/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 122, [30, 28, 15], ⟨239, true, (44177/100000)⟩⟩, ⟨.polynomial 104, [58, 22, 41], ⟨125, true, (364081/500000)⟩⟩, ⟨.polynomial 34, [59, 57, 18], ⟨257, true, (72137/200000)⟩⟩, ⟨.polynomial 35, [46, 21, 22], ⟨257, false, (43487/100000)⟩⟩, ⟨.polynomial 35, [1, 47, 23], ⟨279, false, (261563/1000000)⟩⟩, ⟨.polynomial 123, [26, 34, 12], ⟨128, true, (7371/12500)⟩⟩, ⟨.polynomial 81, [61, 35, 47], ⟨278, true, (337/800)⟩⟩, ⟨.polynomial 124, [36, 35, 21], ⟨289, true, (291749/500000)⟩⟩]
def state110 : List Endpoint := [⟨289, true, (291749/500000)⟩, ⟨278, true, (337/800)⟩, ⟨128, true, (7371/12500)⟩, ⟨279, false, (261563/1000000)⟩, ⟨257, false, (43487/100000)⟩, ⟨257, true, (72137/200000)⟩, ⟨125, true, (364081/500000)⟩, ⟨239, true, (44177/100000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 36, [28, 59, 58], ⟨145, true, (18959/50000)⟩⟩, ⟨.polynomial 37, [59, 17, 21], ⟨158, true, (415841/1000000)⟩⟩, ⟨.polynomial 38, [26, 29, 57], ⟨569, true, (199213/500000)⟩⟩, ⟨.polynomial 40, [2], ⟨134, false, (31041/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [58, 41, 70, 43, 44, 10, 2], ⟨156, true, (430683/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [57, 0, 34, 70, 39, 65, 38], ⟨468, true, (121271/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,3, false⟩, [10, 30, 69, 71, 20, 14], ⟨236, true, (65177/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [11, 31, 70, 72, 26, 8], ⟨268, true, (158047/1000000)⟩⟩]
def state111 : List Endpoint := [⟨268, true, (158047/1000000)⟩, ⟨236, true, (65177/500000)⟩, ⟨468, true, (121271/1000000)⟩, ⟨156, true, (430683/1000000)⟩, ⟨134, false, (31041/50000)⟩, ⟨569, true, (199213/500000)⟩, ⟨158, true, (415841/1000000)⟩, ⟨145, true, (18959/50000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨268, true, (158047/1000000)⟩, ⟨236, true, (65177/500000)⟩, ⟨468, true, (121271/1000000)⟩, ⟨156, true, (430683/1000000)⟩, ⟨134, false, (31041/50000)⟩, ⟨569, true, (199213/500000)⟩, ⟨289, true, (291749/500000)⟩, ⟨128, true, (7371/12500)⟩, ⟨279, false, (261563/1000000)⟩, ⟨257, false, (43487/100000)⟩, ⟨257, true, (72137/200000)⟩, ⟨125, true, (364081/500000)⟩, ⟨239, true, (44177/100000)⟩, ⟨123, true, (429117/1000000)⟩, ⟨59, true, (90907/250000)⟩, ⟨28, true, (374699/1000000)⟩, ⟨127, true, (27601/100000)⟩, ⟨357, true, (286979/1000000)⟩, ⟨567, true, (34937/200000)⟩, ⟨46, true, (120903/1000000)⟩, ⟨279, true, (93689/500000)⟩, ⟨579, true, (130741/1000000)⟩, ⟨457, true, (9659/50000)⟩, ⟨246, true, (145773/1000000)⟩, ⟨148, true, (167221/1000000)⟩, ⟨38, true, (13019/40000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52647048763/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 25, 32, 33, 34, 35, 36, 38, 41, 49, 59, 60, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [9, 18, 35, 37, 36, 20], ⟨269, true, (23561/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [27, 6, 0, 38, 28, 31], ⟨156, false, (255889/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [28, 7, 1, 39, 28], ⟨569, false, (471501/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [0, 31, 24, 21, 39, 2], ⟨279, true, (189151/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,9, true⟩, [1, 32, 25, 22, 1], ⟨579, false, (25477/125000)⟩⟩]
def state112 : List Endpoint := [⟨579, false, (25477/125000)⟩, ⟨279, true, (189151/1000000)⟩, ⟨569, false, (471501/1000000)⟩, ⟨156, false, (255889/500000)⟩, ⟨269, true, (23561/125000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-374699/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-13019/40000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-90907/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-44177/100000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-429117/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-291749/500000),[])]
def factor8 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-7371/12500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-364081/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((31041/50000),[])]
def factor13 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-167221/1000000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-65177/500000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-121271/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-199213/500000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-23561/125000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((40341/50000),[]), (1,[3, 8])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-130741/1000000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12]), ((25477/125000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-286979/1000000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-189151/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((261563/1000000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-430683/1000000),[])]
def factor29 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((255889/500000),[])]
def factor30 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-120903/1000000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-145773/1000000),[])]
def factor34 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-27601/100000),[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-72137/200000),[])]
def factor37 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-158047/1000000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (374699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((374699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (13019/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((13019/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (90907/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((90907/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨239, true, (44177/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((44177/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (429117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((429117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (291749/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((291749/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (7371/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((7371/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (364081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((364081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (31041/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((31041/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (167221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((167221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (65177/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((65177/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (121271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((121271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (199213/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((199213/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (23561/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((23561/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (9659/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((9659/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (130741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((130741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, false, (25477/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((25477/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (286979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((286979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (189151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((189151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, false, (261563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,7,9)) ≤ (((261563/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (430683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((430683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (255889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((255889/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (120903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((120903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (145773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((145773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (27601/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((27601/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (72137/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((72137/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (158047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((158047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((133281/1000000),(470329/1000000)), ((34289/250000),(386911/1000000)), ((204783/250000),(215791/250000)), ((109557/250000),(30437/50000)), ((204783/250000),(215791/250000)), ((697023/1000000),(35049/40000)), ((15681/50000),(118087/250000)), ((110827/500000),(182233/500000)), ((322861/1000000),(21531/50000)), ((323411/500000),(165199/200000)), ((807349/1000000),(119089/125000)), ((196849/1000000),(17811/40000)), ((31283/250000),(36499/200000)), ((441417/500000),1)]

def box0 : Box := [((133281/1000000),(470329/1000000)), ((31283/250000),(17389/40000)), ((283451/500000),(220/251)), ((23343/55000),(220/251)), ((543051/1000000),(220/251)), ((529671/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((702049/1000000),1), ((196849/1000000),(31657/55000)), ((31283/250000),(456949/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(133281/1000000)⟩, ⟨1,1,true,(31283/250000)⟩, ⟨2,11,true,(196849/1000000)⟩, ⟨3,4,true,(543051/1000000)⟩, ⟨3,12,false,(456949/1000000)⟩, ⟨4,12,true,(31283/250000)⟩, ⟨5,1,false,(17389/40000)⟩, ⟨5,2,true,(283451/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((133281/1000000),(470329/1000000)), ((31283/250000),(386911/1000000)), ((122943/200000),(220/251)), ((23343/55000),(220/251)), ((204783/250000),(220/251)), ((36981/62500),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((71573/100000),1), ((196849/1000000),(31657/55000)), ((31283/250000),(36499/200000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(386911/1000000)⟩, ⟨6,2,true,(122943/200000)⟩, ⟨6,5,true,(285559/500000)⟩, ⟨7,10,true,(70863/100000)⟩, ⟨8,5,true,(36981/62500)⟩, ⟨8,10,true,(71573/100000)⟩, ⟨9,4,true,(204783/250000)⟩, ⟨9,12,false,(36499/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((133281/1000000),(470329/1000000)), ((31283/250000),(386911/1000000)), ((122943/200000),(215791/250000)), ((109557/250000),(30437/50000)), ((204783/250000),(220/251)), ((697023/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((807349/1000000),(119089/125000)), ((196849/1000000),(561509/1000000)), ((31283/250000),(36499/200000)), ((441417/500000),1)]
def cutGroup2 : List Cut := [⟨9,13,true,(441417/500000)⟩, ⟨10,5,true,(697023/1000000)⟩, ⟨11,2,false,(215791/250000)⟩, ⟨11,3,true,(109557/250000)⟩, ⟨11,10,true,(807349/1000000)⟩, ⟨12,3,false,(30437/50000)⟩, ⟨13,10,false,(119089/125000)⟩, ⟨13,11,false,(561509/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((133281/1000000),(470329/1000000)), ((31283/250000),(386911/1000000)), ((122943/200000),(215791/250000)), ((109557/250000),(30437/50000)), ((204783/250000),(220/251)), ((697023/1000000),(35049/40000)), ((15681/50000),(583037/1000000)), ((176623/1000000),(469729/1000000)), ((172253/1000000),(630543/1000000)), ((69323/125000),(220/251)), ((807349/1000000),(119089/125000)), ((196849/1000000),(17811/40000)), ((31283/250000),(36499/200000)), ((441417/500000),1)]
def cutGroup3 : List Cut := [⟨14,11,false,(493103/1000000)⟩, ⟨15,5,false,(35049/40000)⟩, ⟨16,7,true,(176623/1000000)⟩, ⟨17,11,false,(17811/40000)⟩, ⟨18,7,false,(469729/1000000)⟩, ⟨19,6,false,(583037/1000000)⟩, ⟨20,6,true,(15681/50000)⟩, ⟨21,8,false,(630543/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((133281/1000000),(470329/1000000)), ((31283/250000),(386911/1000000)), ((122943/200000),(215791/250000)), ((109557/250000),(30437/50000)), ((204783/250000),(220/251)), ((697023/1000000),(35049/40000)), ((15681/50000),(583037/1000000)), ((94121/500000),(46719/100000)), ((314283/1000000),(553337/1000000)), ((140201/250000),(165199/200000)), ((807349/1000000),(119089/125000)), ((196849/1000000),(17811/40000)), ((31283/250000),(36499/200000)), ((441417/500000),1)]
def cutGroup4 : List Cut := [⟨22,9,false,(165199/200000)⟩, ⟨23,9,true,(140201/250000)⟩, ⟨24,8,true,(224903/1000000)⟩, ⟨25,8,false,(146799/250000)⟩, ⟨26,8,true,(314283/1000000)⟩, ⟨27,8,false,(553337/1000000)⟩, ⟨28,7,false,(46719/100000)⟩, ⟨29,7,true,(94121/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133281/1000000),(470329/1000000)), ((34289/250000),(386911/1000000)), ((122943/200000),(215791/250000)), ((109557/250000),(30437/50000)), ((204783/250000),(220/251)), ((697023/1000000),(35049/40000)), ((15681/50000),(118087/250000)), ((94121/500000),(182233/500000)), ((322861/1000000),(21531/50000)), ((323411/500000),(165199/200000)), ((807349/1000000),(119089/125000)), ((196849/1000000),(17811/40000)), ((31283/250000),(36499/200000)), ((441417/500000),1)]
def cutGroup5 : List Cut := [⟨30,9,true,(323411/500000)⟩, ⟨31,7,false,(3441/8000)⟩, ⟨32,7,false,(182233/500000)⟩, ⟨33,6,false,(141041/250000)⟩, ⟨34,1,true,(34289/250000)⟩, ⟨34,6,false,(118087/250000)⟩, ⟨35,8,true,(322861/1000000)⟩, ⟨36,8,false,(21531/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨37,7,true,(110827/500000)⟩, ⟨38,2,true,(204783/250000)⟩, ⟨38,4,false,(215791/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  exact coordinate_false p hbox hs hstate112


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppp
