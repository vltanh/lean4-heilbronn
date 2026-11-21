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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmpmm

/-! The scalar contradiction of the BC/FS route BoundsRpmppmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-44030386257/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-73748957709/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((27246044563/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-10641576027/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((2946249863/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17373521703/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7211/50000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-66711655531/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((117308811/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-110173299/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨148, false, (741551626149/1000000000000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨248, false, (259802851/400000000)⟩, ⟨124, false, (43797456427/50000000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨38, false, (242089398261/500000000000)⟩, ⟨37, false, (25783274841/40000000000)⟩, ⟨13, false, (164475410109/250000000000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298641549471/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨34, true, (7093043159/20000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (174125250653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (741551626149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((741551626149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (375449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((375449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (8208353927/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((8208353927/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (87522628109/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((87522628109/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10349542869/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10349542869/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (259802851/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((259802851/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43797456427/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43797456427/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (328950016799/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((328950016799/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (164168454291/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((164168454291/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (328950016799/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((328950016799/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (164475410109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((164475410109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376151/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376151/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (242089398261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((242089398261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (25783274841/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((25783274841/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (164475410109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((164475410109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (8236413231/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((8236413231/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (298641549471/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-298641549471/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124716803961/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124716803961/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535733509197/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535733509197/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (265717/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-265717/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265717/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265717/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2768948553/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2768948553/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (330242896833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-330242896833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1763586769/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1763586769/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (137480393249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-137480393249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7093043159/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7093043159/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (174125250653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-174125250653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 45, 54, 48, 13], ⟨56, true, (8453/50000)⟩⟩, ⟨.polynomial 1, [62, 40, 59, 42, 6], ⟨24, true, (13151/62500)⟩⟩, ⟨.polynomial 2, [59, 35, 56, 38, 17], ⟨346, true, (25051/200000)⟩⟩, ⟨.polynomial 3, [58, 38, 55, 39, 20], ⟨138, true, (661/3125)⟩⟩, ⟨.polynomial 4, [60, 37, 58, 38, 19], ⟨356, true, (76733/500000)⟩⟩, ⟨.polynomial 5, [60, 25, 51, 39, 16], ⟨139, true, (115169/1000000)⟩⟩, ⟨.polynomial 6, [47, 60, 32, 69, 46, 61, 23], ⟨126, true, (123011/1000000)⟩⟩, ⟨.polynomial 7, [25, 63, 37, 57, 1, 56, 17], ⟨137, true, (26691/200000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (26691/200000)⟩, ⟨126, true, (123011/1000000)⟩, ⟨139, true, (115169/1000000)⟩, ⟨356, true, (76733/500000)⟩, ⟨138, true, (661/3125)⟩, ⟨346, true, (25051/200000)⟩, ⟨24, true, (13151/62500)⟩, ⟨56, true, (8453/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 48, 41, 6, 62, 49, 17], ⟨16, true, (5783/40000)⟩⟩, ⟨.polynomial 9, [7, 42, 49, 64, 69, 45, 17], ⟨46, true, (72153/500000)⟩⟩, ⟨.polynomial 10, [61, 2, 38, 65, 59, 46, 12], ⟨47, true, (56549/500000)⟩⟩, ⟨.polynomial 11, [51, 7, 49, 47, 50, 44, 19], ⟨468, true, (72231/500000)⟩⟩, ⟨.polynomial 12, [68, 37, 61, 48, 65, 41, 24], ⟨357, true, (17993/100000)⟩⟩, ⟨.polynomial 13, [69, 31, 63, 43, 68, 32, 15], ⟨79, true, (117821/1000000)⟩⟩, ⟨.polynomial 14, [68, 4, 11], ⟨34, true, (362561/1000000)⟩⟩, ⟨.polynomial 15, [69, 6, 48], ⟨13, true, (13223/40000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (13223/40000)⟩, ⟨34, true, (362561/1000000)⟩, ⟨79, true, (117821/1000000)⟩, ⟨357, true, (17993/100000)⟩, ⟨468, true, (72231/500000)⟩, ⟨47, true, (56549/500000)⟩, ⟨46, true, (72153/500000)⟩, ⟨16, true, (5783/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 63, 41], ⟨14, true, (149549/500000)⟩⟩, ⟨.polynomial 17, [66, 3, 36], ⟨59, true, (303821/1000000)⟩⟩, ⟨.polynomial 18, [58, 56, 6], ⟨248, true, (165231/500000)⟩⟩, ⟨.polynomial 19, [6, 49, 38], ⟨359, true, (36593/100000)⟩⟩, ⟨.polynomial 20, [4, 34], ⟨17, true, (122283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [37, 16, 20, 75, 67, 15, 41], ⟨169, true, (19457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [37, 55, 13, 76, 7, 58], ⟨346, true, (126373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [38, 56, 14, 77, 74, 60, 52], ⟨456, true, (16523/125000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (16523/125000)⟩, ⟨346, true, (126373/1000000)⟩, ⟨169, true, (19457/200000)⟩, ⟨17, true, (122283/1000000)⟩, ⟨359, true, (36593/100000)⟩, ⟨248, true, (165231/500000)⟩, ⟨59, true, (303821/1000000)⟩, ⟨14, true, (149549/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [37, 55, 69, 78, 74, 58, 45], ⟨156, true, (66417/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [37, 50, 4, 14, 7, 52, 45], ⟨579, true, (119061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 48, 5, 75, 11, 63, 62], ⟨347, true, (216379/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [37, 1, 13, 76, 17, 3, 51], ⟨467, true, (155131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 5, 68, 72, 90, 84, 79], ⟨56, true, (113831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 6, 69, 73, 90, 13, 12], ⟨16, true, (77917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 7, 70, 74, 89, 83, 19], ⟨67, true, (30547/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 64, 24, 75, 73, 68, 60], ⟨456, true, (3307/25000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (3307/25000)⟩, ⟨67, true, (30547/250000)⟩, ⟨16, true, (77917/500000)⟩, ⟨56, true, (113831/500000)⟩, ⟨467, true, (155131/1000000)⟩, ⟨347, true, (216379/1000000)⟩, ⟨579, true, (119061/1000000)⟩, ⟨156, true, (66417/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [38, 20, 70, 72, 39, 32], ⟨146, false, (731283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 58, 25, 6, 13, 60, 53], ⟨579, true, (122001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 0, 64, 21, 18, 84, 80], ⟨17, true, (38659/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [36, 1, 65, 22, 68, 10, 13], ⟨167, true, (123637/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 0, 8, 61, 34, 97, 96], ⟨27, true, (112851/1000000)⟩⟩, ⟨.polynomial 21, [91, 7, 70], ⟨13, true, (170917/500000)⟩⟩, ⟨.polynomial 22, [92, 7, 70], ⟨37, true, (77047/250000)⟩⟩, ⟨.polynomial 23, [88, 4, 61], ⟨15, true, (85159/250000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (85159/250000)⟩, ⟨37, true, (77047/250000)⟩, ⟨13, true, (170917/500000)⟩, ⟨27, true, (112851/1000000)⟩, ⟨167, true, (123637/1000000)⟩, ⟨17, true, (38659/250000)⟩, ⟨579, true, (122001/1000000)⟩, ⟨146, false, (731283/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (85159/250000)⟩, ⟨37, true, (77047/250000)⟩, ⟨13, true, (170917/500000)⟩, ⟨27, true, (112851/1000000)⟩, ⟨167, true, (123637/1000000)⟩, ⟨17, true, (38659/250000)⟩, ⟨579, true, (122001/1000000)⟩, ⟨146, false, (731283/1000000)⟩, ⟨456, true, (3307/25000)⟩, ⟨56, true, (113831/500000)⟩, ⟨467, true, (155131/1000000)⟩, ⟨248, true, (165231/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨38, false, (242089398261/500000000000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298641549471/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 21, 35, 41, 42, 43, 44, 45, 48, 49, 51, 52, 53, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 92, 94, 96, 98, 100, 101, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [30, 10, 4], ⟨146, true, (46471/125000)⟩⟩, ⟨.polynomial 25, [3, 50, 52, 1, 24], ⟨18, true, (743/3125)⟩⟩, ⟨.polynomial 1, [58, 13, 56, 45, 19], ⟨24, true, (54049/250000)⟩⟩, ⟨.polynomial 3, [5, 41, 54, 42, 27], ⟨138, true, (43723/200000)⟩⟩, ⟨.polynomial 5, [6, 30, 52, 41, 24], ⟨139, true, (124051/1000000)⟩⟩, ⟨.polynomial 6, [48, 57, 4, 62, 47, 7, 29], ⟨126, true, (140581/1000000)⟩⟩, ⟨.polynomial 26, [46, 11, 38, 7, 45, 56, 20], ⟨47, true, (61327/500000)⟩⟩, ⟨.polynomial 27, [46, 48, 6, 52, 43, 18, 24], ⟨346, true, (138569/1000000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (138569/1000000)⟩, ⟨47, true, (61327/500000)⟩, ⟨126, true, (140581/1000000)⟩, ⟨139, true, (124051/1000000)⟩, ⟨138, true, (43723/200000)⟩, ⟨24, true, (54049/250000)⟩, ⟨18, true, (743/3125)⟩, ⟨146, true, (46471/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [50, 4, 49, 47, 19, 44, 26], ⟨468, true, (152739/1000000)⟩⟩, ⟨.polynomial 12, [62, 39, 59, 48, 10, 41, 30], ⟨357, true, (184769/1000000)⟩⟩, ⟨.polynomial 28, [66, 1, 8, 52, 64, 9, 27], ⟨46, true, (169137/1000000)⟩⟩, ⟨.polynomial 13, [64, 36, 11, 44, 13, 17, 25], ⟨79, true, (142393/1000000)⟩⟩, ⟨.polynomial 16, [5, 17, 42], ⟨14, true, (37029/100000)⟩⟩, ⟨.polynomial 17, [63, 1, 19], ⟨59, true, (178697/500000)⟩⟩, ⟨.polynomial 18, [56, 55, 5], ⟨248, true, (338739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 27, 24, 67, 63, 10, 41], ⟨169, true, (101083/1000000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (101083/1000000)⟩, ⟨248, true, (338739/1000000)⟩, ⟨59, true, (178697/500000)⟩, ⟨14, true, (37029/100000)⟩, ⟨79, true, (142393/1000000)⟩, ⟨46, true, (169137/1000000)⟩, ⟨357, true, (184769/1000000)⟩, ⟨468, true, (152739/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [38, 50, 63, 68, 16, 53, 43], ⟨156, true, (352247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 47, 22, 10, 3, 48, 43], ⟨579, true, (31421/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 46, 23, 68, 7, 26, 17], ⟨467, true, (171343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 11, 61, 65, 75, 21, 6], ⟨16, true, (167511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 12, 62, 66, 23, 21, 13], ⟨67, true, (141903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 57, 15, 67, 65, 61, 53], ⟨456, true, (132301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 4, 55, 12, 24, 22, 70], ⟨17, true, (165319/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [36, 5, 56, 13, 59, 6, 7], ⟨167, true, (127097/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (127097/1000000)⟩, ⟨17, true, (165319/1000000)⟩, ⟨456, true, (132301/1000000)⟩, ⟨67, true, (141903/1000000)⟩, ⟨16, true, (167511/1000000)⟩, ⟨467, true, (171343/1000000)⟩, ⟨579, true, (31421/250000)⟩, ⟨156, true, (352247/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [31, 0, 5, 54, 21, 80, 79], ⟨27, true, (114411/1000000)⟩⟩, ⟨.polynomial 21, [77, 5, 61], ⟨13, true, (353511/1000000)⟩⟩, ⟨.polynomial 22, [78, 5, 61], ⟨37, true, (327903/1000000)⟩⟩, ⟨.polynomial 23, [77, 4, 55], ⟨15, true, (351319/1000000)⟩⟩, ⟨.polynomial 24, [58, 9, 4], ⟨146, true, (4893/12500)⟩⟩, ⟨.polynomial 25, [3, 78, 80, 1, 52], ⟨18, true, (122789/500000)⟩⟩, ⟨.polynomial 1, [86, 15, 84, 73, 47], ⟨24, true, (108563/500000)⟩⟩, ⟨.polynomial 3, [5, 69, 82, 70, 55], ⟨138, true, (219933/1000000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (219933/1000000)⟩, ⟨24, true, (108563/500000)⟩, ⟨18, true, (122789/500000)⟩, ⟨146, true, (4893/12500)⟩, ⟨15, true, (351319/1000000)⟩, ⟨37, true, (327903/1000000)⟩, ⟨13, true, (353511/1000000)⟩, ⟨27, true, (114411/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨138, true, (219933/1000000)⟩, ⟨24, true, (108563/500000)⟩, ⟨18, true, (122789/500000)⟩, ⟨146, true, (4893/12500)⟩, ⟨15, true, (351319/1000000)⟩, ⟨37, true, (327903/1000000)⟩, ⟨13, true, (353511/1000000)⟩, ⟨27, true, (114411/1000000)⟩, ⟨17, true, (165319/1000000)⟩, ⟨456, true, (132301/1000000)⟩, ⟨579, true, (31421/250000)⟩, ⟨248, true, (338739/1000000)⟩, ⟨146, false, (731283/1000000)⟩, ⟨56, true, (113831/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 17, 39, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [6, 27, 47, 36, 22], ⟨139, true, (62851/500000)⟩⟩, ⟨.polynomial 6, [43, 52, 4, 57, 42, 7, 26], ⟨126, true, (3603/25000)⟩⟩, ⟨.polynomial 26, [41, 10, 34, 7, 40, 51, 18], ⟨47, true, (126999/1000000)⟩⟩, ⟨.polynomial 27, [41, 43, 6, 47, 38, 14, 22], ⟨346, true, (141709/1000000)⟩⟩, ⟨.polynomial 11, [45, 4, 44, 42, 15, 39, 24], ⟨468, true, (9631/62500)⟩⟩, ⟨.polynomial 12, [57, 35, 54, 43, 10, 37, 28], ⟨357, true, (188037/1000000)⟩⟩, ⟨.polynomial 28, [61, 1, 8, 47, 59, 9, 25], ⟨46, true, (44199/250000)⟩⟩, ⟨.polynomial 13, [59, 33, 11, 40, 13, 17, 23], ⟨79, true, (146647/1000000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (146647/1000000)⟩, ⟨46, true, (44199/250000)⟩, ⟨357, true, (188037/1000000)⟩, ⟨468, true, (9631/62500)⟩, ⟨346, true, (141709/1000000)⟩, ⟨47, true, (126999/1000000)⟩, ⟨126, true, (3603/25000)⟩, ⟨139, true, (62851/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [59, 1, 4], ⟨34, true, (82301/200000)⟩⟩, ⟨.polynomial 16, [6, 17, 39], ⟨14, true, (192659/500000)⟩⟩, ⟨.polynomial 17, [59, 2, 20], ⟨59, true, (365331/1000000)⟩⟩, ⟨.polynomial 18, [52, 51, 6], ⟨248, true, (5314/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 26, 25, 63, 59, 11, 39], ⟨169, true, (101513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 43, 21, 10, 2, 44, 40], ⟨579, true, (25333/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 42, 22, 63, 5, 53, 52], ⟨347, true, (111649/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 43, 23, 64, 8, 24, 18], ⟨467, true, (87611/500000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (87611/500000)⟩, ⟨347, true, (111649/500000)⟩, ⟨579, true, (25333/200000)⟩, ⟨169, true, (101513/1000000)⟩, ⟨248, true, (5314/15625)⟩, ⟨59, true, (365331/1000000)⟩, ⟨14, true, (192659/500000)⟩, ⟨34, true, (82301/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 12, 57, 61, 71, 22, 6], ⟨16, true, (171293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 13, 58, 62, 24, 22, 14], ⟨67, true, (146429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [38, 53, 16, 63, 61, 57, 50], ⟨456, true, (26461/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 48, 52, 4, 54, 22, 6], ⟨167, true, (16141/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 6, 53, 14, 26, 24, 67], ⟨17, true, (168937/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [33, 1, 5, 51, 22, 76, 75], ⟨27, true, (114917/1000000)⟩⟩, ⟨.polynomial 21, [73, 5, 57], ⟨13, true, (357293/1000000)⟩⟩, ⟨.polynomial 22, [74, 5, 57], ⟨37, true, (332429/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (332429/1000000)⟩, ⟨13, true, (357293/1000000)⟩, ⟨27, true, (114917/1000000)⟩, ⟨17, true, (168937/1000000)⟩, ⟨167, true, (16141/125000)⟩, ⟨456, true, (26461/200000)⟩, ⟨67, true, (146429/1000000)⟩, ⟨16, true, (171293/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [73, 3, 52], ⟨15, true, (354937/1000000)⟩⟩, ⟨.polynomial 24, [55, 9, 5], ⟨146, true, (7947/20000)⟩⟩, ⟨.polynomial 25, [3, 74, 76, 1, 50], ⟨18, true, (1551/6250)⟩⟩, ⟨.polynomial 1, [82, 15, 80, 69, 46], ⟨24, true, (108639/500000)⟩⟩, ⟨.polynomial 3, [5, 65, 78, 66, 53], ⟨138, true, (5509/25000)⟩⟩, ⟨.polynomial 5, [6, 56, 76, 65, 51], ⟨139, true, (31559/250000)⟩⟩, ⟨.polynomial 6, [72, 81, 4, 86, 71, 7, 55], ⟨126, true, (29043/200000)⟩⟩, ⟨.polynomial 26, [70, 10, 63, 7, 69, 80, 47], ⟨47, true, (128163/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (128163/1000000)⟩, ⟨126, true, (29043/200000)⟩, ⟨139, true, (31559/250000)⟩, ⟨138, true, (5509/25000)⟩, ⟨24, true, (108639/500000)⟩, ⟨18, true, (1551/6250)⟩, ⟨146, true, (7947/20000)⟩, ⟨15, true, (354937/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [70, 72, 6, 76, 67, 20, 51], ⟨346, true, (5701/40000)⟩⟩, ⟨.polynomial 11, [74, 4, 73, 71, 21, 68, 53], ⟨468, true, (38587/250000)⟩⟩, ⟨.polynomial 12, [86, 64, 83, 72, 10, 66, 57], ⟨357, true, (188787/1000000)⟩⟩, ⟨.polynomial 28, [90, 1, 8, 76, 88, 9, 54], ⟨46, true, (89553/500000)⟩⟩, ⟨.polynomial 13, [88, 62, 11, 69, 13, 22, 52], ⟨79, true, (18497/125000)⟩⟩, ⟨.polynomial 14, [88, 1, 4], ⟨34, true, (414631/1000000)⟩⟩, ⟨.polynomial 16, [6, 17, 68], ⟨14, true, (3901/10000)⟩⟩, ⟨.polynomial 17, [88, 2, 25], ⟨59, true, (367641/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (367641/1000000)⟩, ⟨14, true, (3901/10000)⟩, ⟨34, true, (414631/1000000)⟩, ⟨79, true, (18497/125000)⟩, ⟨46, true, (89553/500000)⟩, ⟨357, true, (188787/1000000)⟩, ⟨468, true, (38587/250000)⟩, ⟨346, true, (5701/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (367641/1000000)⟩, ⟨14, true, (3901/10000)⟩, ⟨34, true, (414631/1000000)⟩, ⟨46, true, (89553/500000)⟩, ⟨357, true, (188787/1000000)⟩, ⟨468, true, (38587/250000)⟩, ⟨346, true, (5701/40000)⟩, ⟨47, true, (128163/1000000)⟩, ⟨126, true, (29043/200000)⟩, ⟨139, true, (31559/250000)⟩, ⟨24, true, (108639/500000)⟩, ⟨146, true, (7947/20000)⟩, ⟨15, true, (354937/1000000)⟩, ⟨37, true, (332429/1000000)⟩, ⟨13, true, (357293/1000000)⟩, ⟨27, true, (114917/1000000)⟩, ⟨17, true, (168937/1000000)⟩, ⟨456, true, (26461/200000)⟩, ⟨146, false, (731283/1000000)⟩, ⟨56, true, (113831/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [47, 46, 5], ⟨248, true, (85087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [31, 21, 20, 58, 54, 10, 34], ⟨169, true, (25413/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [31, 38, 18, 9, 2, 39, 35], ⟨579, true, (126951/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 37, 19, 58, 5, 48, 47], ⟨347, true, (11187/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 38, 20, 59, 7, 21, 15], ⟨467, true, (176387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 11, 52, 56, 66, 19, 6], ⟨16, true, (86253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 12, 53, 57, 21, 19, 13], ⟨67, true, (147597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [33, 48, 15, 58, 56, 52, 45], ⟨456, true, (66153/500000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (66153/500000)⟩, ⟨67, true, (147597/1000000)⟩, ⟨16, true, (86253/500000)⟩, ⟨467, true, (176387/1000000)⟩, ⟨347, true, (11187/50000)⟩, ⟨579, true, (126951/1000000)⟩, ⟨169, true, (25413/250000)⟩, ⟨248, true, (85087/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 43, 47, 4, 49, 19, 6], ⟨167, true, (1623/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 6, 48, 13, 23, 21, 62], ⟨17, true, (42531/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [28, 1, 5, 46, 20, 71, 70], ⟨27, true, (23013/200000)⟩⟩, ⟨.polynomial 21, [68, 5, 52], ⟨13, true, (179253/500000)⟩⟩, ⟨.polynomial 22, [69, 5, 52], ⟨37, true, (333597/1000000)⟩⟩, ⟨.polynomial 23, [68, 3, 47], ⟨15, true, (89031/250000)⟩⟩, ⟨.polynomial 24, [50, 9, 5], ⟨146, true, (399227/1000000)⟩⟩, ⟨.polynomial 25, [3, 69, 71, 1, 45], ⟨18, true, (248997/1000000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (248997/1000000)⟩, ⟨146, true, (399227/1000000)⟩, ⟨15, true, (89031/250000)⟩, ⟨37, true, (333597/1000000)⟩, ⟨13, true, (179253/500000)⟩, ⟨27, true, (23013/200000)⟩, ⟨17, true, (42531/250000)⟩, ⟨167, true, (1623/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [77, 15, 75, 64, 41], ⟨24, true, (217307/1000000)⟩⟩, ⟨.polynomial 3, [5, 60, 73, 61, 48], ⟨138, true, (220497/1000000)⟩⟩, ⟨.polynomial 5, [6, 51, 71, 60, 46], ⟨139, true, (15801/125000)⟩⟩, ⟨.polynomial 26, [64, 9, 57, 6, 63, 74, 41], ⟨47, true, (257/2000)⟩⟩, ⟨.polynomial 27, [64, 66, 5, 70, 61, 19, 45], ⟨346, true, (35691/250000)⟩⟩, ⟨.polynomial 11, [68, 3, 67, 65, 20, 62, 47], ⟨468, true, (154403/1000000)⟩⟩, ⟨.polynomial 12, [80, 58, 77, 66, 9, 60, 51], ⟨357, true, (188981/1000000)⟩⟩, ⟨.polynomial 28, [84, 1, 7, 70, 82, 8, 48], ⟨46, true, (179839/1000000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (179839/1000000)⟩, ⟨357, true, (188981/1000000)⟩, ⟨468, true, (154403/1000000)⟩, ⟨346, true, (35691/250000)⟩, ⟨47, true, (257/2000)⟩, ⟨139, true, (15801/125000)⟩, ⟨138, true, (220497/1000000)⟩, ⟨24, true, (217307/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [82, 56, 10, 63, 12, 21, 46], ⟨79, true, (29679/200000)⟩⟩, ⟨.polynomial 14, [82, 1, 4], ⟨34, true, (415603/1000000)⟩⟩, ⟨.polynomial 16, [6, 16, 62], ⟨14, true, (48953/125000)⟩⟩, ⟨.polynomial 17, [82, 2, 24], ⟨59, true, (184173/500000)⟩⟩, ⟨.polynomial 18, [75, 74, 6], ⟨248, true, (340403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 49, 48, 86, 82, 10, 62], ⟨169, true, (101697/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [59, 66, 20, 10, 2, 67, 63], ⟨579, true, (63519/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [59, 65, 21, 86, 5, 76, 75], ⟨347, true, (223877/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (223877/1000000)⟩, ⟨579, true, (63519/500000)⟩, ⟨169, true, (101697/1000000)⟩, ⟨248, true, (340403/1000000)⟩, ⟨59, true, (184173/500000)⟩, ⟨14, true, (48953/125000)⟩, ⟨34, true, (415603/1000000)⟩, ⟨79, true, (29679/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (223877/1000000)⟩, ⟨579, true, (63519/500000)⟩, ⟨169, true, (101697/1000000)⟩, ⟨248, true, (340403/1000000)⟩, ⟨14, true, (48953/125000)⟩, ⟨46, true, (179839/1000000)⟩, ⟨357, true, (188981/1000000)⟩, ⟨346, true, (35691/250000)⟩, ⟨47, true, (257/2000)⟩, ⟨24, true, (217307/1000000)⟩, ⟨146, true, (399227/1000000)⟩, ⟨15, true, (89031/250000)⟩, ⟨37, true, (333597/1000000)⟩, ⟨13, true, (179253/500000)⟩, ⟨27, true, (23013/200000)⟩, ⟨17, true, (42531/250000)⟩, ⟨456, true, (66153/500000)⟩, ⟨146, false, (731283/1000000)⟩, ⟨56, true, (113831/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 8, 9, 11, 12, 15, 17, 18, 19, 20, 21, 22, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [27, 33, 15, 54, 5, 16, 10], ⟨467, true, (44189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [27, 8, 47, 51, 61, 14, 5], ⟨16, true, (172893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 9, 48, 52, 16, 14, 10], ⟨67, true, (36979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [25, 37, 41, 3, 43, 13, 5], ⟨167, true, (130067/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [24, 5, 42, 10, 17, 15, 56], ⟨17, true, (170507/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 1, 4, 40, 14, 65, 64], ⟨27, true, (115109/1000000)⟩⟩, ⟨.polynomial 21, [62, 4, 46], ⟨13, true, (358893/1000000)⟩⟩, ⟨.polynomial 22, [63, 4, 46], ⟨37, true, (83479/250000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (83479/250000)⟩, ⟨13, true, (358893/1000000)⟩, ⟨27, true, (115109/1000000)⟩, ⟨17, true, (170507/1000000)⟩, ⟨167, true, (130067/1000000)⟩, ⟨67, true, (36979/250000)⟩, ⟨16, true, (172893/1000000)⟩, ⟨467, true, (44189/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [62, 3, 41], ⟨15, true, (356507/1000000)⟩⟩, ⟨.polynomial 24, [44, 8, 5], ⟨146, true, (399823/1000000)⟩⟩, ⟨.polynomial 25, [3, 63, 65, 1, 39], ⟨18, true, (49853/200000)⟩⟩, ⟨.polynomial 1, [71, 14, 69, 58, 35], ⟨24, true, (217313/1000000)⟩⟩, ⟨.polynomial 3, [5, 54, 67, 55, 42], ⟨138, true, (220541/1000000)⟩⟩, ⟨.polynomial 5, [6, 45, 65, 54, 40], ⟨139, true, (126463/1000000)⟩⟩, ⟨.polynomial 26, [58, 9, 51, 6, 57, 68, 35], ⟨47, true, (643/5000)⟩⟩, ⟨.polynomial 27, [58, 60, 5, 64, 55, 18, 39], ⟨346, true, (142837/1000000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (142837/1000000)⟩, ⟨47, true, (643/5000)⟩, ⟨139, true, (126463/1000000)⟩, ⟨138, true, (220541/1000000)⟩, ⟨24, true, (217313/1000000)⟩, ⟨18, true, (49853/200000)⟩, ⟨146, true, (399823/1000000)⟩, ⟨15, true, (356507/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [62, 3, 61, 59, 19, 56, 41], ⟨468, true, (154417/1000000)⟩⟩, ⟨.polynomial 12, [74, 52, 71, 60, 9, 54, 45], ⟨357, true, (94517/500000)⟩⟩, ⟨.polynomial 28, [78, 1, 7, 64, 76, 8, 42], ⟨46, true, (22509/125000)⟩⟩, ⟨.polynomial 13, [76, 50, 10, 57, 12, 20, 40], ⟨79, true, (9283/62500)⟩⟩, ⟨.polynomial 14, [76, 1, 4], ⟨34, true, (415909/1000000)⟩⟩, ⟨.polynomial 16, [6, 16, 56], ⟨14, true, (392107/1000000)⟩⟩, ⟨.polynomial 17, [76, 2, 23], ⟨59, true, (184283/500000)⟩⟩, ⟨.polynomial 18, [69, 68, 6], ⟨248, true, (340417/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (340417/1000000)⟩, ⟨59, true, (184283/500000)⟩, ⟨14, true, (392107/1000000)⟩, ⟨34, true, (415909/1000000)⟩, ⟨79, true, (9283/62500)⟩, ⟨46, true, (22509/125000)⟩, ⟨357, true, (94517/500000)⟩, ⟨468, true, (154417/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 43, 42, 80, 76, 10, 56], ⟨169, true, (101711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 60, 20, 10, 2, 61, 57], ⟨579, true, (25413/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 59, 21, 80, 5, 70, 69], ⟨347, true, (223921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 60, 22, 81, 8, 43, 17], ⟨467, true, (176873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [54, 12, 74, 78, 88, 21, 6], ⟨16, true, (21627/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 13, 75, 79, 23, 21, 14], ⟨67, true, (148007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 64, 68, 3, 70, 20, 5], ⟨167, true, (130139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 5, 69, 13, 24, 22, 83], ⟨17, true, (170629/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (170629/1000000)⟩, ⟨167, true, (130139/1000000)⟩, ⟨67, true, (148007/1000000)⟩, ⟨16, true, (21627/125000)⟩, ⟨467, true, (176873/1000000)⟩, ⟨347, true, (223921/1000000)⟩, ⟨579, true, (25413/200000)⟩, ⟨169, true, (101711/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (170629/1000000)⟩, ⟨167, true, (130139/1000000)⟩, ⟨67, true, (148007/1000000)⟩, ⟨16, true, (21627/125000)⟩, ⟨467, true, (176873/1000000)⟩, ⟨579, true, (25413/200000)⟩, ⟨248, true, (340417/1000000)⟩, ⟨24, true, (217313/1000000)⟩, ⟨456, true, (66153/500000)⟩, ⟨146, false, (731283/1000000)⟩, ⟨56, true, (113831/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 8, 20, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 1, 4, 27, 7, 52, 51], ⟨27, true, (57561/500000)⟩⟩, ⟨.polynomial 21, [49, 4, 33], ⟨13, true, (44877/125000)⟩⟩, ⟨.polynomial 22, [50, 4, 33], ⟨37, true, (334007/1000000)⟩⟩, ⟨.polynomial 23, [49, 3, 28], ⟨15, true, (356629/1000000)⟩⟩, ⟨.polynomial 24, [31, 8, 5], ⟨146, true, (100003/250000)⟩⟩, ⟨.polynomial 25, [3, 50, 52, 1, 26], ⟨18, true, (249351/1000000)⟩⟩, ⟨.polynomial 1, [58, 12, 56, 45, 22], ⟨24, true, (108657/500000)⟩⟩, ⟨.polynomial 3, [5, 41, 54, 42, 29], ⟨138, true, (44111/200000)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (44111/200000)⟩, ⟨24, true, (108657/500000)⟩, ⟨18, true, (249351/1000000)⟩, ⟨146, true, (100003/250000)⟩, ⟨15, true, (356629/1000000)⟩, ⟨37, true, (334007/1000000)⟩, ⟨13, true, (44877/125000)⟩, ⟨27, true, (57561/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [6, 32, 52, 41, 27], ⟨139, true, (1581/12500)⟩⟩, ⟨.polynomial 6, [48, 57, 4, 62, 47, 7, 31], ⟨126, true, (14571/100000)⟩⟩, ⟨.polynomial 26, [46, 10, 39, 7, 45, 56, 23], ⟨47, true, (128631/1000000)⟩⟩, ⟨.polynomial 27, [46, 48, 6, 52, 43, 17, 27], ⟨346, true, (7143/50000)⟩⟩, ⟨.polynomial 11, [50, 4, 49, 47, 18, 44, 29], ⟨468, true, (154421/1000000)⟩⟩, ⟨.polynomial 12, [62, 40, 59, 48, 10, 42, 33], ⟨357, true, (189049/1000000)⟩⟩, ⟨.polynomial 28, [66, 1, 8, 52, 64, 9, 30], ⟨46, true, (36029/200000)⟩⟩, ⟨.polynomial 13, [64, 38, 11, 45, 13, 20, 28], ⟨79, true, (14857/100000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (14857/100000)⟩, ⟨46, true, (36029/200000)⟩, ⟨357, true, (189049/1000000)⟩, ⟨468, true, (154421/1000000)⟩, ⟨346, true, (7143/50000)⟩, ⟨47, true, (128631/1000000)⟩, ⟨126, true, (14571/100000)⟩, ⟨139, true, (1581/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [64, 1, 4], ⟨34, true, (83201/200000)⟩⟩, ⟨.polynomial 16, [6, 17, 44], ⟨14, true, (19613/50000)⟩⟩, ⟨.polynomial 17, [64, 2, 23], ⟨59, true, (73727/200000)⟩⟩, ⟨.polynomial 18, [57, 56, 6], ⟨248, true, (340421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 31, 30, 68, 64, 11, 44], ⟨169, true, (20343/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [41, 48, 21, 10, 2, 49, 45], ⟨579, true, (63537/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 47, 22, 68, 5, 58, 57], ⟨347, true, (111967/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 48, 23, 69, 8, 31, 18], ⟨467, true, (17691/100000)⟩⟩]
def state24 : List Endpoint := [⟨467, true, (17691/100000)⟩, ⟨347, true, (111967/500000)⟩, ⟨579, true, (63537/500000)⟩, ⟨169, true, (20343/200000)⟩, ⟨248, true, (340421/1000000)⟩, ⟨59, true, (73727/200000)⟩, ⟨14, true, (19613/50000)⟩, ⟨34, true, (83201/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 12, 62, 66, 76, 22, 6], ⟨16, true, (34611/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 13, 63, 67, 24, 22, 14], ⟨67, true, (74017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 58, 16, 68, 66, 62, 55], ⟨456, true, (132307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 53, 57, 4, 59, 22, 6], ⟨167, true, (130161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 6, 58, 14, 26, 24, 72], ⟨17, true, (42667/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [38, 1, 5, 56, 22, 81, 80], ⟨27, true, (57563/500000)⟩⟩, ⟨.polynomial 21, [78, 5, 62], ⟨13, true, (71811/200000)⟩⟩, ⟨.polynomial 22, [79, 5, 62], ⟨37, true, (167017/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (167017/500000)⟩, ⟨13, true, (71811/200000)⟩, ⟨27, true, (57563/500000)⟩, ⟨17, true, (42667/250000)⟩, ⟨167, true, (130161/1000000)⟩, ⟨456, true, (132307/1000000)⟩, ⟨67, true, (74017/500000)⟩, ⟨16, true, (34611/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, true, (167017/500000)⟩, ⟨13, true, (71811/200000)⟩, ⟨27, true, (57563/500000)⟩, ⟨17, true, (42667/250000)⟩, ⟨167, true, (130161/1000000)⟩, ⟨456, true, (132307/1000000)⟩, ⟨467, true, (17691/100000)⟩, ⟨579, true, (63537/500000)⟩, ⟨248, true, (340421/1000000)⟩, ⟨56, true, (113831/500000)⟩, ⟨356, true, (76733/500000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨349, false, (8208353927/10000000000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨123, false, (328950016799/500000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (535733509197/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 8, 10, 12, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [44, 3, 24], ⟨15, true, (89167/250000)⟩⟩, ⟨.polynomial 24, [27, 7, 5], ⟨146, true, (400071/1000000)⟩⟩, ⟨.polynomial 25, [3, 45, 47, 1, 22], ⟨18, true, (124689/500000)⟩⟩, ⟨.polynomial 3, [4, 36, 48, 37, 24], ⟨138, true, (220559/1000000)⟩⟩, ⟨.polynomial 5, [5, 27, 46, 36, 22], ⟨139, true, (25297/200000)⟩⟩, ⟨.polynomial 6, [43, 51, 3, 55, 42, 6, 26], ⟨126, true, (145721/1000000)⟩⟩, ⟨.polynomial 26, [41, 9, 34, 6, 40, 50, 18], ⟨47, true, (402/3125)⟩⟩, ⟨.polynomial 27, [41, 43, 5, 46, 38, 15, 22], ⟨346, true, (142867/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (142867/1000000)⟩, ⟨47, true, (402/3125)⟩, ⟨126, true, (145721/1000000)⟩, ⟨139, true, (25297/200000)⟩, ⟨138, true, (220559/1000000)⟩, ⟨18, true, (124689/500000)⟩, ⟨146, true, (400071/1000000)⟩, ⟨15, true, (89167/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [45, 4, 44, 42, 16, 39, 24], ⟨468, true, (77211/500000)⟩⟩, ⟨.polynomial 12, [56, 35, 53, 43, 9, 37, 28], ⟨357, true, (94527/500000)⟩⟩, ⟨.polynomial 28, [59, 1, 7, 47, 58, 8, 25], ⟨46, true, (22521/125000)⟩⟩, ⟨.polynomial 13, [58, 33, 10, 40, 12, 18, 23], ⟨79, true, (18573/125000)⟩⟩, ⟨.polynomial 14, [58, 1, 4], ⟨34, true, (83207/200000)⟩⟩, ⟨.polynomial 16, [6, 16, 39], ⟨14, true, (98077/250000)⟩⟩, ⟨.polynomial 17, [58, 2, 21], ⟨59, true, (184329/500000)⟩⟩, ⟨.polynomial 29, [55, 52, 7], ⟨234, true, (328867/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (328867/1000000)⟩, ⟨59, true, (184329/500000)⟩, ⟨14, true, (98077/250000)⟩, ⟨34, true, (83207/200000)⟩, ⟨79, true, (18573/125000)⟩, ⟨46, true, (22521/125000)⟩, ⟨357, true, (94527/500000)⟩, ⟨468, true, (77211/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [56, 10, 47], ⟨123, true, (331721/1000000)⟩⟩, ⟨.polynomial 18, [54, 53, 8], ⟨248, true, (170211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 28, 27, 64, 60, 13, 41], ⟨169, true, (101717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 45, 22, 12, 4, 46, 42], ⟨579, true, (31769/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 44, 23, 64, 7, 55, 54], ⟨347, true, (111969/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 45, 24, 65, 10, 26, 19], ⟨467, true, (176923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 14, 59, 62, 71, 23, 8], ⟨16, true, (43267/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 15, 60, 63, 25, 23, 16], ⟨67, true, (74021/500000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (74021/500000)⟩, ⟨16, true, (43267/250000)⟩, ⟨467, true, (176923/1000000)⟩, ⟨347, true, (111969/500000)⟩, ⟨579, true, (31769/250000)⟩, ⟨169, true, (101717/1000000)⟩, ⟨248, true, (170211/500000)⟩, ⟨123, true, (331721/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 49, 53, 3, 55, 22, 5], ⟨167, true, (130169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 5, 54, 15, 26, 24, 67], ⟨17, true, (4267/25000)⟩⟩, ⟨.polynomial 21, [72, 3, 57], ⟨13, true, (89767/250000)⟩⟩, ⟨.polynomial 22, [73, 3, 57], ⟨37, true, (167021/500000)⟩⟩, ⟨.polynomial 23, [72, 2, 52], ⟨15, true, (8917/25000)⟩⟩, ⟨.polynomial 24, [55, 7, 4], ⟨146, true, (100023/250000)⟩⟩, ⟨.polynomial 26, [65, 4, 58, 2, 64, 74, 42], ⟨47, true, (128643/1000000)⟩⟩, ⟨.polynomial 27, [65, 67, 1, 70, 62, 13, 46], ⟨346, true, (14287/100000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (14287/100000)⟩, ⟨47, true, (128643/1000000)⟩, ⟨146, true, (100023/250000)⟩, ⟨15, true, (8917/25000)⟩, ⟨37, true, (167021/500000)⟩, ⟨13, true, (89767/250000)⟩, ⟨17, true, (4267/25000)⟩, ⟨167, true, (130169/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨346, true, (14287/100000)⟩, ⟨47, true, (128643/1000000)⟩, ⟨15, true, (8917/25000)⟩, ⟨37, true, (167021/500000)⟩, ⟨13, true, (89767/250000)⟩, ⟨17, true, (4267/25000)⟩, ⟨579, true, (31769/250000)⟩, ⟨248, true, (170211/500000)⟩, ⟨123, true, (331721/1000000)⟩, ⟨234, true, (328867/1000000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨134, false, (87522628109/100000000000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 4, 5, 6, 12, 14, 15, 16, 43, 44, 46, 49, 51, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 69, 70, 72, 73, 74, 76, 77, 78, 79, 81] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [34, 19, 31, 25, 3, 21, 14], ⟨357, true, (37811/200000)⟩⟩, ⟨.polynomial 13, [35, 16, 3, 23, 5, 7, 12], ⟨79, true, (148587/1000000)⟩⟩, ⟨.polynomial 31, [11, 17, 29, 24, 10, 20, 14], ⟨279, true, (63331/500000)⟩⟩, ⟨.polynomial 16, [4, 8, 22], ⟨14, true, (392323/1000000)⟩⟩, ⟨.polynomial 17, [35, 2, 10], ⟨59, true, (368663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [19, 24, 10, 6, 0, 25, 21], ⟨579, true, (127077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [19, 6, 32, 34, 41, 10, 2], ⟨16, true, (10817/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [17, 1, 29, 6, 11, 9, 37], ⟨17, true, (42671/250000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (42671/250000)⟩, ⟨16, true, (10817/62500)⟩, ⟨579, true, (127077/1000000)⟩, ⟨59, true, (368663/1000000)⟩, ⟨14, true, (392323/1000000)⟩, ⟨279, true, (63331/500000)⟩, ⟨79, true, (148587/1000000)⟩, ⟨357, true, (37811/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [41, 1, 31], ⟨13, true, (11221/31250)⟩⟩, ⟨.polynomial 23, [40, 1, 26], ⟨15, true, (89171/250000)⟩⟩, ⟨.polynomial 13, [44, 25, 0, 32, 1, 4, 21], ⟨79, true, (148589/1000000)⟩⟩, ⟨.polynomial 17, [42, 0, 5], ⟨59, true, (184333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [22, 6, 34, 11, 3, 2, 42], ⟨17, true, (34137/200000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (34137/200000)⟩, ⟨59, true, (184333/500000)⟩, ⟨79, true, (148589/1000000)⟩, ⟨15, true, (89171/250000)⟩, ⟨13, true, (11221/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-11221/31250),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-184333/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-170211/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-34137/200000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-63331/500000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (11221/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((11221/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (184333/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((184333/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (170211/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((170211/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (34137/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((34137/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (63331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((63331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((123947/1000000),(23263/50000)), ((61823/500000),(23069/50000)), ((566529/1000000),(174793/200000)), ((132983/250000),(174793/200000)), ((544463/1000000),(174793/200000)), ((26737/50000),(876053/1000000)), ((4429/12500),(644161/1000000)), ((123947/1000000),(385363/1000000)), ((62577/250000),(275483/500000)), ((96243/200000),(782567/1000000)), ((740319/1000000),1), ((136163/1000000),(485601/1000000)), ((61823/500000),(113309/250000)), ((706957/1000000),1)]

def box0 : Box := [((123849/1000000),(465557/1000000)), ((6181/50000),(231131/500000)), ((56627/100000),(437259/500000)), ((265717/500000),(437259/500000)), ((544399/1000000),(437259/500000)), ((534443/1000000),(876151/1000000)), ((354061/1000000),(644757/1000000)), ((123849/1000000),(193607/500000)), ((220763/1000000),(551597/1000000)), ((451353/1000000),(782803/1000000)), ((23087/31250),1), ((66709/500000),(486077/1000000)), ((6181/50000),(453739/1000000)), ((706597/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(66709/500000)⟩, ⟨1,0,false,(465557/1000000)⟩, ⟨1,5,true,(534443/1000000)⟩, ⟨2,4,true,(544399/1000000)⟩, ⟨2,12,false,(453739/1000000)⟩, ⟨3,11,false,(486077/1000000)⟩, ⟨4,10,true,(23087/31250)⟩, ⟨5,13,true,(706597/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123849/1000000),(465557/1000000)), ((6181/50000),(231131/500000)), ((113257/200000),(437259/500000)), ((265717/500000),(437259/500000)), ((544399/1000000),(437259/500000)), ((534443/1000000),(876151/1000000)), ((88519/250000),(644757/1000000)), ((123849/1000000),(96447/250000)), ((125141/500000),(3447/6250)), ((240471/500000),(782743/1000000)), ((23087/31250),1), ((66709/500000),(486077/1000000)), ((6181/50000),(453739/1000000)), ((706597/1000000),1)]
def cutGroup1 : List Cut := [⟨6,8,true,(226883/1000000)⟩, ⟨7,8,true,(125141/500000)⟩, ⟨8,9,false,(782743/1000000)⟩, ⟨9,8,false,(3447/6250)⟩, ⟨9,9,true,(240471/500000)⟩, ⟨10,7,false,(96447/250000)⟩, ⟨11,6,true,(88519/250000)⟩, ⟨12,2,true,(113257/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123849/1000000),(465557/1000000)), ((6181/50000),(461641/1000000)), ((113257/200000),(874053/1000000)), ((265717/500000),(437259/500000)), ((544399/1000000),(437259/500000)), ((534443/1000000),(876151/1000000)), ((88539/250000),(161069/250000)), ((15491/125000),(192889/500000)), ((125141/500000),(3447/6250)), ((240471/500000),(782743/1000000)), ((148027/200000),1), ((34029/250000),(486077/1000000)), ((6181/50000),(453739/1000000)), ((706597/1000000),1)]
def cutGroup2 : List Cut := [⟨0,11,true,(34029/250000)⟩, ⟨4,2,false,(874053/1000000)⟩, ⟨4,10,true,(148027/200000)⟩, ⟨13,7,true,(15491/125000)⟩, ⟨14,6,false,(161069/250000)⟩, ⟨10,7,false,(192889/500000)⟩, ⟨11,1,false,(461641/1000000)⟩, ⟨11,6,true,(88539/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15491/125000),(465557/1000000)), ((61823/500000),(461641/1000000)), ((113273/200000),(874053/1000000)), ((66489/125000),(874053/1000000)), ((544399/1000000),(874053/1000000)), ((534443/1000000),(109509/125000)), ((88539/250000),(161069/250000)), ((15491/125000),(192889/500000)), ((125141/500000),(3447/6250)), ((240471/500000),(782743/1000000)), ((148027/200000),1), ((34029/250000),(486077/1000000)), ((61823/500000),(453739/1000000)), ((706597/1000000),1)]
def cutGroup3 : List Cut := [⟨15,4,false,(874053/1000000)⟩, ⟨16,0,true,(15491/125000)⟩, ⟨17,5,false,(109509/125000)⟩, ⟨18,12,true,(61823/500000)⟩, ⟨19,1,true,(61823/500000)⟩, ⟨12,2,true,(113273/200000)⟩, ⟨20,3,false,(874053/1000000)⟩, ⟨21,3,true,(66489/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15491/125000),(23263/50000)), ((61823/500000),(461641/1000000)), ((113273/200000),(174793/200000)), ((66489/125000),(874053/1000000)), ((544463/1000000),(874053/1000000)), ((26737/50000),(109509/125000)), ((88539/250000),(161069/250000)), ((15491/125000),(192889/500000)), ((125141/500000),(3447/6250)), ((240471/500000),(782743/1000000)), ((740319/1000000),1), ((136163/1000000),(485601/1000000)), ((61823/500000),(113309/250000)), ((706597/1000000),1)]
def cutGroup4 : List Cut := [⟨0,11,true,(136163/1000000)⟩, ⟨1,0,false,(23263/50000)⟩, ⟨1,5,true,(26737/50000)⟩, ⟨2,4,true,(544463/1000000)⟩, ⟨2,12,false,(113309/250000)⟩, ⟨3,11,false,(485601/1000000)⟩, ⟨4,2,false,(174793/200000)⟩, ⟨4,10,true,(740319/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15491/125000),(23263/50000)), ((61823/500000),(461641/1000000)), ((113273/200000),(174793/200000)), ((66489/125000),(874053/1000000)), ((544463/1000000),(874053/1000000)), ((26737/50000),(109509/125000)), ((88539/250000),(644161/1000000)), ((123947/1000000),(385363/1000000)), ((62577/250000),(275483/500000)), ((96243/200000),(782567/1000000)), ((740319/1000000),1), ((136163/1000000),(485601/1000000)), ((61823/500000),(113309/250000)), ((706957/1000000),1)]
def cutGroup5 : List Cut := [⟨5,13,true,(706957/1000000)⟩, ⟨13,7,true,(123947/1000000)⟩, ⟨14,6,false,(644161/1000000)⟩, ⟨7,8,true,(62577/250000)⟩, ⟨8,9,false,(782567/1000000)⟩, ⟨9,8,false,(275483/500000)⟩, ⟨9,9,true,(96243/200000)⟩, ⟨10,7,false,(385363/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨11,1,false,(23069/50000)⟩, ⟨11,6,true,(4429/12500)⟩, ⟨15,4,false,(174793/200000)⟩, ⟨16,0,true,(123947/1000000)⟩, ⟨17,5,false,(876053/1000000)⟩, ⟨12,2,true,(566529/1000000)⟩, ⟨20,3,false,(174793/200000)⟩, ⟨21,3,true,(132983/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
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
  exact coordinate_bounds p hbox hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5019890811/40000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-21506094/244140625))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-604590239/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4825196631/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-9278179471/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-713962227/8000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-18446024489/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-142419373691/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-564984279/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-36968025637/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨148, false, (92293026741/125000000000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨248, false, (161643933477/250000000000)⟩, ⟨124, false, (54737176697/62500000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨59, false, (657319210907/1000000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨38, false, (96607464413/200000000000)⟩, ⟨37, false, (321950705551/500000000000)⟩, ⟨13, false, (65731432029/100000000000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (304346986369/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨245, true, (7121406019/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (7101845387/40000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨34, true, (71016466813/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (175805004699/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (92293026741/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((92293026741/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (750319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (164107048219/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((164107048219/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (109358760931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((109358760931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (103471896501/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((103471896501/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (161643933477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((161643933477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54737176697/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54737176697/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (657319210907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((657319210907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (131150508967/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((131150508967/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (657319210907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((657319210907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65731432029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65731432029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376053/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376053/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (96607464413/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((96607464413/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (321950705551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((321950705551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65731432029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65731432029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32898154613/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32898154613/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (304346986369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-304346986369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (15635479843/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15635479843/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (273599007251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-273599007251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13307147657/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13307147657/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (3334027781/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-3334027781/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (7121406019/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-7121406019/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (332485742797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-332485742797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7101845387/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7101845387/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (13906564321/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-13906564321/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (71016466813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-71016466813/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (175805004699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-175805004699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 45, 54, 48, 13], ⟨56, true, (21389/125000)⟩⟩, ⟨.polynomial 1, [62, 40, 59, 42, 6], ⟨24, true, (211141/1000000)⟩⟩, ⟨.polynomial 2, [59, 35, 56, 38, 17], ⟨346, true, (125549/1000000)⟩⟩, ⟨.polynomial 3, [58, 38, 55, 39, 20], ⟨138, true, (106057/500000)⟩⟩, ⟨.polynomial 4, [60, 37, 58, 38, 19], ⟨356, true, (78061/500000)⟩⟩, ⟨.polynomial 5, [60, 25, 51, 39, 16], ⟨139, true, (58447/500000)⟩⟩, ⟨.polynomial 6, [47, 60, 32, 69, 46, 61, 23], ⟨126, true, (15427/125000)⟩⟩, ⟨.polynomial 7, [25, 63, 37, 57, 1, 56, 17], ⟨137, true, (67357/500000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (67357/500000)⟩, ⟨126, true, (15427/125000)⟩, ⟨139, true, (58447/500000)⟩, ⟨356, true, (78061/500000)⟩, ⟨138, true, (106057/500000)⟩, ⟨346, true, (125549/1000000)⟩, ⟨24, true, (211141/1000000)⟩, ⟨56, true, (21389/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 48, 41, 6, 62, 49, 17], ⟨16, true, (72583/500000)⟩⟩, ⟨.polynomial 9, [7, 42, 49, 64, 69, 45, 17], ⟨46, true, (9041/62500)⟩⟩, ⟨.polynomial 10, [61, 2, 38, 65, 59, 46, 12], ⟨47, true, (113697/1000000)⟩⟩, ⟨.polynomial 11, [51, 7, 49, 47, 50, 44, 19], ⟨468, true, (72397/500000)⟩⟩, ⟨.polynomial 12, [68, 37, 61, 48, 65, 41, 24], ⟨357, true, (90501/500000)⟩⟩, ⟨.polynomial 13, [69, 31, 63, 43, 68, 32, 15], ⟨79, true, (11857/100000)⟩⟩, ⟨.polynomial 14, [68, 4, 11], ⟨34, true, (72641/200000)⟩⟩, ⟨.polynomial 15, [69, 6, 48], ⟨13, true, (165583/500000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (165583/500000)⟩, ⟨34, true, (72641/200000)⟩, ⟨79, true, (11857/100000)⟩, ⟨357, true, (90501/500000)⟩, ⟨468, true, (72397/500000)⟩, ⟨47, true, (113697/1000000)⟩, ⟨46, true, (9041/62500)⟩, ⟨16, true, (72583/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 63, 41], ⟨14, true, (299697/1000000)⟩⟩, ⟨.polynomial 17, [66, 3, 36], ⟨59, true, (30457/100000)⟩⟩, ⟨.polynomial 18, [58, 56, 6], ⟨248, true, (165397/500000)⟩⟩, ⟨.polynomial 19, [6, 49, 38], ⟨359, true, (183501/500000)⟩⟩, ⟨.polynomial 20, [4, 34], ⟨17, true, (122721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [37, 16, 20, 75, 67, 15, 41], ⟨169, true, (48839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [37, 55, 13, 76, 7, 58], ⟨346, true, (63349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [38, 56, 14, 77, 74, 60, 52], ⟨456, true, (33179/250000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (33179/250000)⟩, ⟨346, true, (63349/500000)⟩, ⟨169, true, (48839/500000)⟩, ⟨17, true, (122721/1000000)⟩, ⟨359, true, (183501/500000)⟩, ⟨248, true, (165397/500000)⟩, ⟨59, true, (30457/100000)⟩, ⟨14, true, (299697/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [37, 55, 69, 78, 74, 58, 45], ⟨156, true, (83879/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [37, 50, 4, 14, 7, 52, 45], ⟨579, true, (119161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 48, 5, 75, 11, 63, 62], ⟨347, true, (217069/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [37, 1, 13, 76, 17, 3, 51], ⟨467, true, (155577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 5, 68, 72, 90, 84, 79], ⟨56, true, (230009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 6, 69, 73, 90, 13, 12], ⟨16, true, (156091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 7, 70, 74, 89, 83, 19], ⟨67, true, (61157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 64, 24, 75, 73, 68, 60], ⟨456, true, (66377/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (66377/500000)⟩, ⟨67, true, (61157/500000)⟩, ⟨16, true, (156091/1000000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨467, true, (155577/1000000)⟩, ⟨347, true, (217069/1000000)⟩, ⟨579, true, (119161/1000000)⟩, ⟨156, true, (83879/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [38, 20, 70, 72, 39, 32], ⟨146, false, (91257/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 58, 25, 6, 13, 60, 53], ⟨579, true, (61063/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 0, 64, 21, 18, 84, 80], ⟨17, true, (154819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [36, 1, 65, 22, 68, 10, 13], ⟨167, true, (124187/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 0, 8, 61, 34, 97, 96], ⟨27, true, (14137/125000)⟩⟩, ⟨.polynomial 21, [91, 7, 70], ⟨13, true, (342091/1000000)⟩⟩, ⟨.polynomial 22, [92, 7, 70], ⟨37, true, (154157/500000)⟩⟩, ⟨.polynomial 23, [88, 4, 61], ⟨15, true, (340819/1000000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (340819/1000000)⟩, ⟨37, true, (154157/500000)⟩, ⟨13, true, (342091/1000000)⟩, ⟨27, true, (14137/125000)⟩, ⟨167, true, (124187/1000000)⟩, ⟨17, true, (154819/1000000)⟩, ⟨579, true, (61063/500000)⟩, ⟨146, false, (91257/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (340819/1000000)⟩, ⟨37, true, (154157/500000)⟩, ⟨13, true, (342091/1000000)⟩, ⟨27, true, (14137/125000)⟩, ⟨167, true, (124187/1000000)⟩, ⟨17, true, (154819/1000000)⟩, ⟨579, true, (61063/500000)⟩, ⟨146, false, (91257/125000)⟩, ⟨456, true, (66377/500000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨467, true, (155577/1000000)⟩, ⟨248, true, (165397/500000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨38, false, (96607464413/200000000000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (304346986369/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨245, true, (7121406019/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 21, 35, 41, 42, 43, 44, 45, 48, 49, 51, 52, 53, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 92, 94, 96, 98, 100, 101, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [30, 10, 4], ⟨146, true, (93191/250000)⟩⟩, ⟨.polynomial 25, [3, 50, 52, 1, 24], ⟨18, true, (7467/31250)⟩⟩, ⟨.polynomial 1, [58, 13, 56, 45, 19], ⟨24, true, (678/3125)⟩⟩, ⟨.polynomial 3, [5, 41, 54, 42, 27], ⟨138, true, (219249/1000000)⟩⟩, ⟨.polynomial 5, [6, 30, 52, 41, 24], ⟨139, true, (6291/50000)⟩⟩, ⟨.polynomial 6, [48, 57, 4, 62, 47, 7, 29], ⟨126, true, (141153/1000000)⟩⟩, ⟨.polynomial 26, [46, 11, 38, 7, 45, 56, 20], ⟨47, true, (61547/500000)⟩⟩, ⟨.polynomial 27, [46, 48, 6, 52, 43, 18, 24], ⟨346, true, (69423/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (69423/500000)⟩, ⟨47, true, (61547/500000)⟩, ⟨126, true, (141153/1000000)⟩, ⟨139, true, (6291/50000)⟩, ⟨138, true, (219249/1000000)⟩, ⟨24, true, (678/3125)⟩, ⟨18, true, (7467/31250)⟩, ⟨146, true, (93191/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [50, 4, 49, 47, 19, 44, 26], ⟨468, true, (153131/1000000)⟩⟩, ⟨.polynomial 12, [62, 39, 59, 48, 10, 41, 30], ⟨357, true, (92939/500000)⟩⟩, ⟨.polynomial 28, [66, 1, 8, 52, 64, 9, 27], ⟨46, true, (21211/125000)⟩⟩, ⟨.polynomial 13, [64, 36, 11, 44, 13, 17, 25], ⟨79, true, (71631/500000)⟩⟩, ⟨.polynomial 16, [5, 17, 42], ⟨14, true, (370913/1000000)⟩⟩, ⟨.polynomial 17, [63, 1, 19], ⟨59, true, (89597/250000)⟩⟩, ⟨.polynomial 18, [56, 55, 5], ⟨248, true, (339131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 27, 24, 67, 63, 10, 41], ⟨169, true, (101637/1000000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (101637/1000000)⟩, ⟨248, true, (339131/1000000)⟩, ⟨59, true, (89597/250000)⟩, ⟨14, true, (370913/1000000)⟩, ⟨79, true, (71631/500000)⟩, ⟨46, true, (21211/125000)⟩, ⟨357, true, (92939/500000)⟩, ⟨468, true, (153131/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [38, 50, 63, 68, 16, 53, 43], ⟨156, true, (573/1600)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 47, 22, 10, 3, 48, 43], ⟨579, true, (25163/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 46, 23, 68, 7, 26, 17], ⟨467, true, (171937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 11, 61, 65, 75, 21, 6], ⟨16, true, (8387/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 12, 62, 66, 23, 21, 13], ⟨67, true, (711/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 57, 15, 67, 65, 61, 53], ⟨456, true, (132779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 4, 55, 12, 24, 22, 70], ⟨17, true, (41371/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [36, 5, 56, 13, 59, 6, 7], ⟨167, true, (128001/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (128001/1000000)⟩, ⟨17, true, (41371/250000)⟩, ⟨456, true, (132779/1000000)⟩, ⟨67, true, (711/5000)⟩, ⟨16, true, (8387/50000)⟩, ⟨467, true, (171937/1000000)⟩, ⟨579, true, (25163/200000)⟩, ⟨156, true, (573/1600)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [31, 0, 5, 54, 21, 80, 79], ⟨27, true, (114733/1000000)⟩⟩, ⟨.polynomial 21, [77, 5, 61], ⟨13, true, (17687/50000)⟩⟩, ⟨.polynomial 22, [78, 5, 61], ⟨37, true, (1641/5000)⟩⟩, ⟨.polynomial 23, [77, 4, 55], ⟨15, true, (87871/250000)⟩⟩, ⟨.polynomial 24, [58, 9, 4], ⟨146, true, (196469/500000)⟩⟩, ⟨.polynomial 25, [3, 78, 80, 1, 52], ⟨18, true, (12339/50000)⟩⟩, ⟨.polynomial 1, [86, 15, 84, 73, 47], ⟨24, true, (217897/1000000)⟩⟩, ⟨.polynomial 3, [5, 69, 82, 70, 55], ⟨138, true, (110283/500000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (110283/500000)⟩, ⟨24, true, (217897/1000000)⟩, ⟨18, true, (12339/50000)⟩, ⟨146, true, (196469/500000)⟩, ⟨15, true, (87871/250000)⟩, ⟨37, true, (1641/5000)⟩, ⟨13, true, (17687/50000)⟩, ⟨27, true, (114733/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨138, true, (110283/500000)⟩, ⟨24, true, (217897/1000000)⟩, ⟨18, true, (12339/50000)⟩, ⟨146, true, (196469/500000)⟩, ⟨15, true, (87871/250000)⟩, ⟨37, true, (1641/5000)⟩, ⟨13, true, (17687/50000)⟩, ⟨27, true, (114733/1000000)⟩, ⟨17, true, (41371/250000)⟩, ⟨456, true, (132779/1000000)⟩, ⟨579, true, (25163/200000)⟩, ⟨248, true, (339131/1000000)⟩, ⟨146, false, (91257/125000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨245, true, (7121406019/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 17, 39, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [6, 27, 47, 36, 22], ⟨139, true, (127469/1000000)⟩⟩, ⟨.polynomial 6, [43, 52, 4, 57, 42, 7, 26], ⟨126, true, (144751/1000000)⟩⟩, ⟨.polynomial 26, [41, 10, 34, 7, 40, 51, 18], ⟨47, true, (63739/500000)⟩⟩, ⟨.polynomial 27, [41, 43, 6, 47, 38, 14, 22], ⟨346, true, (142049/1000000)⟩⟩, ⟨.polynomial 11, [45, 4, 44, 42, 15, 39, 24], ⟨468, true, (154497/1000000)⟩⟩, ⟨.polynomial 12, [57, 35, 54, 43, 10, 37, 28], ⟨357, true, (37837/200000)⟩⟩, ⟨.polynomial 28, [61, 1, 8, 47, 59, 9, 25], ⟨46, true, (88761/500000)⟩⟩, ⟨.polynomial 13, [59, 33, 11, 40, 13, 17, 23], ⟨79, true, (73759/500000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (73759/500000)⟩, ⟨46, true, (88761/500000)⟩, ⟨357, true, (37837/200000)⟩, ⟨468, true, (154497/1000000)⟩, ⟨346, true, (142049/1000000)⟩, ⟨47, true, (63739/500000)⟩, ⟨126, true, (144751/1000000)⟩, ⟨139, true, (127469/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [59, 1, 4], ⟨34, true, (412571/1000000)⟩⟩, ⟨.polynomial 16, [6, 17, 39], ⟨14, true, (192981/500000)⟩⟩, ⟨.polynomial 17, [59, 2, 20], ⟨59, true, (366333/1000000)⟩⟩, ⟨.polynomial 18, [52, 51, 6], ⟨248, true, (340497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 26, 25, 63, 59, 11, 39], ⟨169, true, (102071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 43, 21, 10, 2, 44, 40], ⟨579, true, (63399/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 42, 22, 63, 5, 53, 52], ⟨347, true, (224053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 43, 23, 64, 8, 24, 18], ⟨467, true, (87959/500000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (87959/500000)⟩, ⟨347, true, (224053/1000000)⟩, ⟨579, true, (63399/500000)⟩, ⟨169, true, (102071/1000000)⟩, ⟨248, true, (340497/1000000)⟩, ⟨59, true, (366333/1000000)⟩, ⟨14, true, (192981/500000)⟩, ⟨34, true, (412571/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 12, 57, 61, 71, 22, 6], ⟨16, true, (171527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 13, 58, 62, 24, 22, 14], ⟨67, true, (73407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [38, 53, 16, 63, 61, 57, 50], ⟨456, true, (26557/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 48, 52, 4, 54, 22, 6], ⟨167, true, (2023/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 6, 53, 14, 26, 24, 67], ⟨17, true, (169101/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [33, 1, 5, 51, 22, 76, 75], ⟨27, true, (115149/1000000)⟩⟩, ⟨.polynomial 21, [73, 5, 57], ⟨13, true, (357527/1000000)⟩⟩, ⟨.polynomial 22, [74, 5, 57], ⟨37, true, (166407/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (166407/500000)⟩, ⟨13, true, (357527/1000000)⟩, ⟨27, true, (115149/1000000)⟩, ⟨17, true, (169101/1000000)⟩, ⟨167, true, (2023/15625)⟩, ⟨456, true, (26557/200000)⟩, ⟨67, true, (73407/500000)⟩, ⟨16, true, (171527/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [73, 3, 52], ⟨15, true, (355101/1000000)⟩⟩, ⟨.polynomial 24, [55, 9, 5], ⟨146, true, (39839/100000)⟩⟩, ⟨.polynomial 25, [3, 74, 76, 1, 50], ⟨18, true, (399/1600)⟩⟩, ⟨.polynomial 1, [82, 15, 80, 69, 46], ⟨24, true, (218051/1000000)⟩⟩, ⟨.polynomial 3, [5, 65, 78, 66, 53], ⟨138, true, (110497/500000)⟩⟩, ⟨.polynomial 5, [6, 56, 76, 65, 51], ⟨139, true, (32001/250000)⟩⟩, ⟨.polynomial 6, [72, 81, 4, 86, 71, 7, 55], ⟨126, true, (36449/250000)⟩⟩, ⟨.polynomial 26, [70, 10, 63, 7, 69, 80, 47], ⟨47, true, (6433/50000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (6433/50000)⟩, ⟨126, true, (36449/250000)⟩, ⟨139, true, (32001/250000)⟩, ⟨138, true, (110497/500000)⟩, ⟨24, true, (218051/1000000)⟩, ⟨18, true, (399/1600)⟩, ⟨146, true, (39839/100000)⟩, ⟨15, true, (355101/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [70, 72, 6, 76, 67, 20, 51], ⟨346, true, (28563/200000)⟩⟩, ⟨.polynomial 11, [74, 4, 73, 71, 21, 68, 53], ⟨468, true, (154751/1000000)⟩⟩, ⟨.polynomial 12, [86, 64, 83, 72, 10, 66, 57], ⟨357, true, (2968/15625)⟩⟩, ⟨.polynomial 28, [90, 1, 8, 76, 88, 9, 54], ⟨46, true, (179679/1000000)⟩⟩, ⟨.polynomial 13, [88, 62, 11, 69, 13, 22, 52], ⟨79, true, (2977/20000)⟩⟩, ⟨.polynomial 14, [88, 1, 4], ⟨34, true, (207747/500000)⟩⟩, ⟨.polynomial 16, [6, 17, 68], ⟨14, true, (390761/1000000)⟩⟩, ⟨.polynomial 17, [88, 2, 25], ⟨59, true, (46081/125000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (46081/125000)⟩, ⟨14, true, (390761/1000000)⟩, ⟨34, true, (207747/500000)⟩, ⟨79, true, (2977/20000)⟩, ⟨46, true, (179679/1000000)⟩, ⟨357, true, (2968/15625)⟩, ⟨468, true, (154751/1000000)⟩, ⟨346, true, (28563/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (46081/125000)⟩, ⟨14, true, (390761/1000000)⟩, ⟨34, true, (207747/500000)⟩, ⟨46, true, (179679/1000000)⟩, ⟨357, true, (2968/15625)⟩, ⟨468, true, (154751/1000000)⟩, ⟨346, true, (28563/200000)⟩, ⟨47, true, (6433/50000)⟩, ⟨126, true, (36449/250000)⟩, ⟨139, true, (32001/250000)⟩, ⟨24, true, (218051/1000000)⟩, ⟨146, true, (39839/100000)⟩, ⟨15, true, (355101/1000000)⟩, ⟨37, true, (166407/500000)⟩, ⟨13, true, (357527/1000000)⟩, ⟨27, true, (115149/1000000)⟩, ⟨17, true, (169101/1000000)⟩, ⟨456, true, (26557/200000)⟩, ⟨146, false, (91257/125000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨245, true, (7121406019/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [47, 46, 5], ⟨248, true, (340751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [31, 21, 20, 58, 54, 10, 34], ⟨169, true, (25553/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [31, 38, 18, 9, 2, 39, 35], ⟨579, true, (31771/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 37, 19, 58, 5, 48, 47], ⟨347, true, (224467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 38, 20, 59, 7, 21, 15], ⟨467, true, (88499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 11, 52, 56, 66, 19, 6], ⟨16, true, (21593/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 12, 53, 57, 21, 19, 13], ⟨67, true, (73967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [33, 48, 15, 58, 56, 52, 45], ⟨456, true, (66393/500000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (66393/500000)⟩, ⟨67, true, (73967/500000)⟩, ⟨16, true, (21593/125000)⟩, ⟨467, true, (88499/500000)⟩, ⟨347, true, (224467/1000000)⟩, ⟨579, true, (31771/250000)⟩, ⟨169, true, (25553/250000)⟩, ⟨248, true, (340751/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 43, 47, 4, 49, 19, 6], ⟨167, true, (130133/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 6, 48, 13, 23, 21, 62], ⟨17, true, (17029/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [28, 1, 5, 46, 20, 71, 70], ⟨27, true, (11529/100000)⟩⟩, ⟨.polynomial 21, [68, 5, 52], ⟨13, true, (44843/125000)⟩⟩, ⟨.polynomial 22, [69, 5, 52], ⟨37, true, (166967/500000)⟩⟩, ⟨.polynomial 23, [68, 3, 47], ⟨15, true, (35629/100000)⟩⟩, ⟨.polynomial 24, [50, 9, 5], ⟨146, true, (400131/1000000)⟩⟩, ⟨.polynomial 25, [3, 69, 71, 1, 45], ⟨18, true, (125109/500000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (125109/500000)⟩, ⟨146, true, (400131/1000000)⟩, ⟨15, true, (35629/100000)⟩, ⟨37, true, (166967/500000)⟩, ⟨13, true, (44843/125000)⟩, ⟨27, true, (11529/100000)⟩, ⟨17, true, (17029/100000)⟩, ⟨167, true, (130133/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [77, 15, 75, 64, 41], ⟨24, true, (218079/1000000)⟩⟩, ⟨.polynomial 3, [5, 60, 73, 61, 48], ⟨138, true, (55283/250000)⟩⟩, ⟨.polynomial 5, [6, 51, 71, 60, 46], ⟨139, true, (128177/1000000)⟩⟩, ⟨.polynomial 6, [67, 76, 4, 81, 66, 7, 50], ⟨126, true, (14613/100000)⟩⟩, ⟨.polynomial 26, [65, 10, 58, 7, 64, 75, 42], ⟨47, true, (4031/31250)⟩⟩, ⟨.polynomial 27, [65, 67, 6, 71, 62, 20, 46], ⟨346, true, (143039/1000000)⟩⟩, ⟨.polynomial 11, [69, 4, 68, 66, 21, 63, 48], ⟨468, true, (154807/1000000)⟩⟩, ⟨.polynomial 12, [81, 59, 78, 67, 10, 61, 52], ⟨357, true, (190139/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (190139/1000000)⟩, ⟨468, true, (154807/1000000)⟩, ⟨346, true, (143039/1000000)⟩, ⟨47, true, (4031/31250)⟩, ⟨126, true, (14613/100000)⟩, ⟨139, true, (128177/1000000)⟩, ⟨138, true, (55283/250000)⟩, ⟨24, true, (218079/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [85, 1, 8, 71, 83, 9, 49], ⟨46, true, (180367/1000000)⟩⟩, ⟨.polynomial 13, [83, 57, 11, 64, 13, 22, 47], ⟨79, true, (149271/1000000)⟩⟩, ⟨.polynomial 14, [83, 1, 4], ⟨34, true, (208203/500000)⟩⟩, ⟨.polynomial 16, [6, 17, 63], ⟨14, true, (196141/500000)⟩⟩, ⟨.polynomial 17, [83, 2, 25], ⟨59, true, (73871/200000)⟩⟩, ⟨.polynomial 18, [76, 75, 6], ⟨248, true, (340807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 50, 49, 87, 83, 11, 63], ⟨169, true, (102257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [60, 67, 21, 10, 2, 68, 64], ⟨579, true, (31793/250000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (31793/250000)⟩, ⟨169, true, (102257/1000000)⟩, ⟨248, true, (340807/1000000)⟩, ⟨59, true, (73871/200000)⟩, ⟨14, true, (196141/500000)⟩, ⟨34, true, (208203/500000)⟩, ⟨79, true, (149271/1000000)⟩, ⟨46, true, (180367/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (31793/250000)⟩, ⟨169, true, (102257/1000000)⟩, ⟨248, true, (340807/1000000)⟩, ⟨14, true, (196141/500000)⟩, ⟨34, true, (208203/500000)⟩, ⟨46, true, (180367/1000000)⟩, ⟨357, true, (190139/1000000)⟩, ⟨346, true, (143039/1000000)⟩, ⟨47, true, (4031/31250)⟩, ⟨126, true, (14613/100000)⟩, ⟨24, true, (218079/1000000)⟩, ⟨146, true, (400131/1000000)⟩, ⟨15, true, (35629/100000)⟩, ⟨37, true, (166967/500000)⟩, ⟨13, true, (44843/125000)⟩, ⟨27, true, (11529/100000)⟩, ⟨17, true, (17029/100000)⟩, ⟨456, true, (66393/500000)⟩, ⟨146, false, (91257/125000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨245, true, (7121406019/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 34, 16, 55, 4, 45, 44], ⟨347, true, (56149/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 35, 17, 56, 6, 18, 12], ⟨467, true, (177343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [29, 9, 49, 53, 63, 16, 5], ⟨16, true, (43283/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [30, 10, 50, 54, 18, 16, 11], ⟨67, true, (148241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [30, 45, 13, 55, 53, 49, 42], ⟨456, true, (132787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 40, 44, 4, 46, 16, 6], ⟨167, true, (16293/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [27, 6, 45, 12, 20, 18, 59], ⟨17, true, (6827/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 5, 43, 17, 68, 67], ⟨27, true, (115331/1000000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (115331/1000000)⟩, ⟨17, true, (6827/40000)⟩, ⟨167, true, (16293/125000)⟩, ⟨456, true, (132787/1000000)⟩, ⟨67, true, (148241/1000000)⟩, ⟨16, true, (43283/250000)⟩, ⟨467, true, (177343/1000000)⟩, ⟨347, true, (56149/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [65, 5, 49], ⟨13, true, (89783/250000)⟩⟩, ⟨.polynomial 22, [66, 5, 49], ⟨37, true, (334241/1000000)⟩⟩, ⟨.polynomial 23, [65, 3, 44], ⟨15, true, (14267/40000)⟩⟩, ⟨.polynomial 24, [47, 9, 5], ⟨146, true, (400687/1000000)⟩⟩, ⟨.polynomial 25, [3, 66, 68, 1, 42], ⟨18, true, (31311/125000)⟩⟩, ⟨.polynomial 1, [74, 15, 72, 61, 38], ⟨24, true, (43617/200000)⟩⟩, ⟨.polynomial 3, [5, 57, 70, 58, 45], ⟨138, true, (8847/40000)⟩⟩, ⟨.polynomial 5, [6, 48, 68, 57, 43], ⟨139, true, (128231/1000000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (128231/1000000)⟩, ⟨138, true, (8847/40000)⟩, ⟨24, true, (43617/200000)⟩, ⟨18, true, (31311/125000)⟩, ⟨146, true, (400687/1000000)⟩, ⟨15, true, (14267/40000)⟩, ⟨37, true, (334241/1000000)⟩, ⟨13, true, (89783/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [61, 9, 54, 6, 60, 71, 38], ⟨47, true, (129091/1000000)⟩⟩, ⟨.polynomial 27, [61, 63, 5, 67, 58, 19, 42], ⟨346, true, (35777/250000)⟩⟩, ⟨.polynomial 11, [65, 3, 64, 62, 20, 59, 44], ⟨468, true, (154821/1000000)⟩⟩, ⟨.polynomial 12, [77, 55, 74, 63, 9, 57, 48], ⟨357, true, (19019/100000)⟩⟩, ⟨.polynomial 28, [81, 1, 7, 67, 79, 8, 45], ⟨46, true, (90293/500000)⟩⟩, ⟨.polynomial 13, [79, 53, 10, 60, 12, 21, 43], ⟨79, true, (37351/250000)⟩⟩, ⟨.polynomial 14, [79, 1, 4], ⟨34, true, (208347/500000)⟩⟩, ⟨.polynomial 16, [6, 16, 59], ⟨14, true, (196383/500000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (196383/500000)⟩, ⟨34, true, (208347/500000)⟩, ⟨79, true, (37351/250000)⟩, ⟨46, true, (90293/500000)⟩, ⟨357, true, (19019/100000)⟩, ⟨468, true, (154821/1000000)⟩, ⟨346, true, (35777/250000)⟩, ⟨47, true, (129091/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [79, 2, 24], ⟨59, true, (46197/125000)⟩⟩, ⟨.polynomial 18, [72, 71, 6], ⟨248, true, (340821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 46, 45, 83, 79, 10, 59], ⟨169, true, (1598/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 63, 20, 10, 2, 64, 60], ⟨579, true, (127199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [56, 62, 21, 83, 5, 73, 72], ⟨347, true, (224637/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 63, 22, 84, 8, 24, 17], ⟨467, true, (177453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 12, 77, 81, 91, 21, 6], ⟨16, true, (21657/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 13, 78, 82, 23, 21, 14], ⟨67, true, (18541/125000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (18541/125000)⟩, ⟨16, true, (21657/125000)⟩, ⟨467, true, (177453/1000000)⟩, ⟨347, true, (224637/1000000)⟩, ⟨579, true, (127199/1000000)⟩, ⟨169, true, (1598/15625)⟩, ⟨248, true, (340821/1000000)⟩, ⟨59, true, (46197/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨67, true, (18541/125000)⟩, ⟨16, true, (21657/125000)⟩, ⟨467, true, (177453/1000000)⟩, ⟨347, true, (224637/1000000)⟩, ⟨579, true, (127199/1000000)⟩, ⟨169, true, (1598/15625)⟩, ⟨248, true, (340821/1000000)⟩, ⟨357, true, (19019/100000)⟩, ⟨24, true, (43617/200000)⟩, ⟨146, true, (400687/1000000)⟩, ⟨15, true, (14267/40000)⟩, ⟨13, true, (89783/250000)⟩, ⟨456, true, (132787/1000000)⟩, ⟨146, false, (91257/125000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 12, 18, 20, 21, 23, 27, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [18, 30, 34, 3, 36, 9, 5], ⟨167, true, (130411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [17, 5, 35, 8, 12, 11, 48], ⟨17, true, (85399/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [15, 1, 4, 33, 10, 57, 56], ⟨27, true, (7209/62500)⟩⟩, ⟨.polynomial 21, [54, 4, 39], ⟨13, true, (44907/125000)⟩⟩, ⟨.polynomial 22, [55, 4, 39], ⟨37, true, (41791/125000)⟩⟩, ⟨.polynomial 23, [54, 3, 34], ⟨15, true, (178399/500000)⟩⟩, ⟨.polynomial 24, [37, 8, 5], ⟨146, true, (12527/31250)⟩⟩, ⟨.polynomial 25, [3, 55, 57, 1, 32], ⟨18, true, (10023/40000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (10023/40000)⟩, ⟨146, true, (12527/31250)⟩, ⟨15, true, (178399/500000)⟩, ⟨37, true, (41791/125000)⟩, ⟨13, true, (44907/125000)⟩, ⟨27, true, (7209/62500)⟩, ⟨17, true, (85399/500000)⟩, ⟨167, true, (130411/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 1, [63, 14, 61, 51, 28], ⟨24, true, (218087/1000000)⟩⟩, ⟨.polynomial 3, [5, 47, 59, 48, 35], ⟨138, true, (22119/100000)⟩⟩, ⟨.polynomial 5, [6, 38, 57, 47, 33], ⟨139, true, (128249/1000000)⟩⟩, ⟨.polynomial 26, [51, 9, 44, 6, 50, 60, 28], ⟨47, true, (64561/500000)⟩⟩, ⟨.polynomial 27, [51, 53, 5, 56, 48, 18, 32], ⟨346, true, (143129/1000000)⟩⟩, ⟨.polynomial 11, [55, 3, 54, 52, 19, 49, 34], ⟨468, true, (6193/40000)⟩⟩, ⟨.polynomial 12, [66, 45, 63, 53, 9, 47, 38], ⟨357, true, (47551/250000)⟩⟩, ⟨.polynomial 28, [70, 1, 7, 57, 68, 8, 35], ⟨46, true, (11291/62500)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (11291/62500)⟩, ⟨357, true, (47551/250000)⟩, ⟨468, true, (6193/40000)⟩, ⟨346, true, (143129/1000000)⟩, ⟨47, true, (64561/500000)⟩, ⟨139, true, (128249/1000000)⟩, ⟨138, true, (22119/100000)⟩, ⟨24, true, (218087/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [68, 43, 10, 50, 12, 20, 33], ⟨79, true, (149447/1000000)⟩⟩, ⟨.polynomial 14, [68, 1, 4], ⟨34, true, (83357/200000)⟩⟩, ⟨.polynomial 16, [6, 16, 49], ⟨14, true, (9823/25000)⟩⟩, ⟨.polynomial 17, [68, 2, 23], ⟨59, true, (184823/500000)⟩⟩, ⟨.polynomial 18, [62, 61, 6], ⟨248, true, (13633/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 36, 35, 72, 68, 10, 49], ⟨169, true, (25569/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 53, 20, 10, 2, 54, 50], ⟨579, true, (15901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 52, 21, 72, 5, 63, 62], ⟨347, true, (4493/20000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (4493/20000)⟩, ⟨579, true, (15901/125000)⟩, ⟨169, true, (25569/250000)⟩, ⟨248, true, (13633/40000)⟩, ⟨59, true, (184823/500000)⟩, ⟨14, true, (9823/25000)⟩, ⟨34, true, (83357/200000)⟩, ⟨79, true, (149447/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 53, 22, 73, 8, 36, 17], ⟨467, true, (11093/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 12, 67, 70, 80, 21, 6], ⟨16, true, (10831/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 13, 68, 71, 23, 21, 14], ⟨67, true, (74177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 57, 61, 3, 63, 20, 5], ⟨167, true, (130433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 5, 62, 13, 24, 22, 75], ⟨17, true, (170837/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [42, 1, 4, 60, 20, 84, 83], ⟨27, true, (28837/250000)⟩⟩, ⟨.polynomial 21, [81, 4, 66], ⟨13, true, (5614/15625)⟩⟩, ⟨.polynomial 22, [82, 4, 66], ⟨37, true, (167177/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (167177/500000)⟩, ⟨13, true, (5614/15625)⟩, ⟨27, true, (28837/250000)⟩, ⟨17, true, (170837/1000000)⟩, ⟨167, true, (130433/1000000)⟩, ⟨67, true, (74177/500000)⟩, ⟨16, true, (10831/62500)⟩, ⟨467, true, (11093/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, true, (167177/500000)⟩, ⟨13, true, (5614/15625)⟩, ⟨27, true, (28837/250000)⟩, ⟨17, true, (170837/1000000)⟩, ⟨167, true, (130433/1000000)⟩, ⟨467, true, (11093/62500)⟩, ⟨579, true, (15901/125000)⟩, ⟨248, true, (13633/40000)⟩, ⟨456, true, (132787/1000000)⟩, ⟨56, true, (230009/1000000)⟩, ⟨356, true, (78061/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨349, false, (164107048219/200000000000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨123, false, (657319210907/1000000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨15, false, (65731432029/100000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨35, false, (174793/200000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (273599007251/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (332485742797/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 7, 9, 11, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [44, 3, 24], ⟨15, true, (356837/1000000)⟩⟩, ⟨.polynomial 24, [27, 6, 5], ⟨146, true, (400921/1000000)⟩⟩, ⟨.polynomial 25, [3, 45, 47, 1, 22], ⟨18, true, (250603/1000000)⟩⟩, ⟨.polynomial 3, [4, 36, 48, 37, 24], ⟨138, true, (110597/500000)⟩⟩, ⟨.polynomial 5, [5, 27, 46, 36, 22], ⟨139, true, (25651/200000)⟩⟩, ⟨.polynomial 26, [40, 8, 33, 5, 39, 49, 17], ⟨47, true, (129131/1000000)⟩⟩, ⟨.polynomial 27, [40, 42, 4, 45, 37, 13, 21], ⟨346, true, (4473/31250)⟩⟩, ⟨.polynomial 11, [44, 3, 43, 41, 14, 38, 23], ⟨468, true, (77413/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (77413/500000)⟩, ⟨346, true, (4473/31250)⟩, ⟨47, true, (129131/1000000)⟩, ⟨139, true, (25651/200000)⟩, ⟨138, true, (110597/500000)⟩, ⟨18, true, (250603/1000000)⟩, ⟨146, true, (400921/1000000)⟩, ⟨15, true, (356837/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 12, [55, 34, 52, 42, 8, 36, 27], ⟨357, true, (2972/15625)⟩⟩, ⟨.polynomial 28, [58, 1, 6, 46, 57, 7, 24], ⟨46, true, (180679/1000000)⟩⟩, ⟨.polynomial 13, [57, 32, 9, 39, 11, 16, 22], ⟨79, true, (7473/50000)⟩⟩, ⟨.polynomial 14, [57, 1, 4], ⟨34, true, (83363/200000)⟩⟩, ⟨.polynomial 16, [6, 15, 38], ⟨14, true, (49121/125000)⟩⟩, ⟨.polynomial 17, [57, 2, 19], ⟨59, true, (92417/250000)⟩⟩, ⟨.polynomial 18, [51, 50, 6], ⟨248, true, (170413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [35, 25, 24, 61, 57, 10, 38], ⟨169, true, (51139/500000)⟩⟩]
def state27 : List Endpoint := [⟨169, true, (51139/500000)⟩, ⟨248, true, (170413/500000)⟩, ⟨59, true, (92417/250000)⟩, ⟨14, true, (49121/125000)⟩, ⟨34, true, (83363/200000)⟩, ⟨79, true, (7473/50000)⟩, ⟨46, true, (180679/1000000)⟩, ⟨357, true, (2972/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [35, 42, 19, 10, 2, 43, 39], ⟨579, true, (12721/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 41, 20, 61, 5, 52, 51], ⟨347, true, (112327/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 42, 21, 62, 8, 26, 16], ⟨467, true, (177499/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 12, 56, 59, 68, 20, 6], ⟨16, true, (43327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 13, 57, 60, 22, 20, 14], ⟨67, true, (74181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 46, 50, 3, 52, 19, 5], ⟨167, true, (3261/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [33, 5, 51, 13, 23, 21, 64], ⟨17, true, (3417/20000)⟩⟩, ⟨.polynomial 21, [69, 3, 54], ⟨13, true, (89827/250000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (89827/250000)⟩, ⟨17, true, (3417/20000)⟩, ⟨167, true, (3261/25000)⟩, ⟨67, true, (74181/500000)⟩, ⟨16, true, (43327/250000)⟩, ⟨467, true, (177499/1000000)⟩, ⟨347, true, (112327/500000)⟩, ⟨579, true, (12721/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨13, true, (89827/250000)⟩, ⟨17, true, (3417/20000)⟩, ⟨167, true, (3261/25000)⟩, ⟨67, true, (74181/500000)⟩, ⟨467, true, (177499/1000000)⟩, ⟨579, true, (12721/100000)⟩, ⟨248, true, (170413/500000)⟩, ⟨359, false, (750319/1000000)⟩, ⟨135, false, (174793/200000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨128, false, (103471896501/125000000000)⟩, ⟨234, false, (131150508967/200000000000)⟩, ⟨14, false, (376053/500000)⟩, ⟨34, false, (32898154613/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15635479843/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13307147657/25000000000)⟩, ⟨345, true, (25207/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 7, 9, 35, 36, 38, 39, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [36, 3, 22], ⟨37, true, (167181/500000)⟩⟩, ⟨.polynomial 23, [35, 2, 17], ⟨15, true, (7137/20000)⟩⟩, ⟨.polynomial 24, [20, 6, 4], ⟨146, true, (400939/1000000)⟩⟩, ⟨.polynomial 6, [32, 39, 0, 42, 31, 3, 16], ⟨126, true, (29257/200000)⟩⟩, ⟨.polynomial 26, [30, 5, 24, 3, 29, 38, 12], ⟨47, true, (64567/500000)⟩⟩, ⟨.polynomial 27, [30, 32, 2, 35, 28, 11, 15], ⟨346, true, (71569/500000)⟩⟩, ⟨.polynomial 12, [43, 24, 40, 31, 5, 26, 18], ⟨357, true, (19021/100000)⟩⟩, ⟨.polynomial 13, [44, 21, 5, 28, 7, 12, 15], ⟨79, true, (18683/125000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (18683/125000)⟩, ⟨357, true, (19021/100000)⟩, ⟨346, true, (71569/500000)⟩, ⟨47, true, (64567/500000)⟩, ⟨126, true, (29257/200000)⟩, ⟨146, true, (400939/1000000)⟩, ⟨15, true, (7137/20000)⟩, ⟨37, true, (167181/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [3, 9, 26], ⟨14, true, (49123/125000)⟩⟩, ⟨.polynomial 17, [43, 1, 14], ⟨59, true, (184837/500000)⟩⟩, ⟨.polynomial 29, [41, 38, 4], ⟨234, true, (164569/500000)⟩⟩, ⟨.polynomial 30, [42, 7, 34], ⟨123, true, (66457/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [24, 30, 13, 7, 2, 31, 27], ⟨579, true, (127211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [24, 7, 41, 44, 51, 13, 4], ⟨16, true, (2708/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [21, 1, 35, 7, 14, 12, 47], ⟨17, true, (85427/500000)⟩⟩, ⟨.polynomial 21, [51, 1, 38], ⟨13, true, (22457/62500)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (22457/62500)⟩, ⟨17, true, (85427/500000)⟩, ⟨16, true, (2708/15625)⟩, ⟨579, true, (127211/1000000)⟩, ⟨123, true, (66457/200000)⟩, ⟨234, true, (164569/500000)⟩, ⟨59, true, (184837/500000)⟩, ⟨14, true, (49123/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (22457/62500)⟩, ⟨17, true, (85427/500000)⟩, ⟨579, true, (127211/1000000)⟩, ⟨123, true, (66457/200000)⟩, ⟨234, true, (164569/500000)⟩, ⟨248, true, (170413/500000)⟩, ⟨135, false, (174793/200000)⟩, ⟨134, false, (109358760931/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (3334027781/6250000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (13906564321/25000000000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 5, 22, 24, 25, 30, 31, 32, 33, 34, 37, 39, 40, 44, 45, 47, 48, 50, 51, 53] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [20, 1, 10], ⟨15, true, (178427/500000)⟩⟩, ⟨.polynomial 13, [23, 9, 0, 14, 1, 3, 7], ⟨79, true, (74733/500000)⟩⟩, ⟨.polynomial 31, [6, 10, 19, 15, 5, 13, 9], ⟨279, true, (15877/125000)⟩⟩, ⟨.polynomial 17, [23, 1, 5], ⟨59, true, (369677/1000000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (369677/1000000)⟩, ⟨279, true, (15877/125000)⟩, ⟨79, true, (74733/500000)⟩, ⟨15, true, (178427/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-22457/62500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-369677/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-170413/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-15877/125000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (22457/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((22457/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (369677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((369677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (170413/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((170413/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (15877/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((15877/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((12397/100000),(464841/1000000)), ((15457/125000),(230561/500000)), ((283309/500000),(109227/125000)), ((66507/125000),(109227/125000)), ((545641/1000000),(109227/125000)), ((535159/1000000),(87603/100000)), ((354409/1000000),(643999/1000000)), ((12397/100000),(384771/1000000)), ((15667/62500),(275351/500000)), ((240849/500000),(782481/1000000)), ((740887/1000000),1), ((68409/500000),(242459/500000)), ((15457/125000),(90369/200000)), ((141473/200000),1)]

def box0 : Box := [((123947/1000000),(18597/40000)), ((61823/500000),(23069/50000)), ((566529/1000000),(174779/200000)), ((132983/250000),(174793/200000)), ((272813/500000),(174793/200000)), ((21403/40000),(876053/1000000)), ((4429/12500),(644161/1000000)), ((123947/1000000),(385363/1000000)), ((62577/250000),(275483/500000)), ((96243/200000),(782567/1000000)), ((148127/200000),1), ((68243/500000),(121263/250000)), ((61823/500000),(90397/200000)), ((706957/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(68243/500000)⟩, ⟨1,0,false,(18597/40000)⟩, ⟨1,5,true,(21403/40000)⟩, ⟨2,4,true,(272813/500000)⟩, ⟨2,12,false,(90397/200000)⟩, ⟨3,11,false,(121263/250000)⟩, ⟨4,2,false,(174779/200000)⟩, ⟨4,10,true,(148127/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123947/1000000),(18597/40000)), ((61823/500000),(23069/50000)), ((566529/1000000),(174779/200000)), ((132983/250000),(174793/200000)), ((272813/500000),(174793/200000)), ((21403/40000),(876053/1000000)), ((4429/12500),(128817/200000)), ((61979/500000),(384889/1000000)), ((125331/500000),(68857/125000)), ((481619/1000000),(78253/100000)), ((148127/200000),1), ((68243/500000),(121263/250000)), ((61823/500000),(90397/200000)), ((353631/500000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(353631/500000)⟩, ⟨6,7,true,(61979/500000)⟩, ⟨7,6,false,(128817/200000)⟩, ⟨8,8,true,(125331/500000)⟩, ⟨9,9,false,(78253/100000)⟩, ⟨10,8,false,(68857/125000)⟩, ⟨10,9,true,(481619/1000000)⟩, ⟨11,7,false,(384889/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61979/500000),(18597/40000)), ((15457/125000),(461263/1000000)), ((566563/1000000),(174779/200000)), ((132983/250000),(174793/200000)), ((272813/500000),(174779/200000)), ((21403/40000),(438021/500000)), ((177177/500000),(128817/200000)), ((61979/500000),(384889/1000000)), ((125331/500000),(68857/125000)), ((481619/1000000),(78253/100000)), ((148127/200000),1), ((68243/500000),(121263/250000)), ((15457/125000),(90397/200000)), ((353631/500000),1)]
def cutGroup2 : List Cut := [⟨12,1,false,(461263/1000000)⟩, ⟨12,6,true,(177177/500000)⟩, ⟨13,4,false,(174779/200000)⟩, ⟨14,0,true,(61979/500000)⟩, ⟨15,5,false,(438021/500000)⟩, ⟨16,12,true,(15457/125000)⟩, ⟨17,1,true,(15457/125000)⟩, ⟨18,2,true,(566563/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61979/500000),(464881/1000000)), ((15457/125000),(461263/1000000)), ((566563/1000000),(174779/200000)), ((132999/250000),(174779/200000)), ((545641/1000000),(174779/200000)), ((535119/1000000),(438021/500000)), ((177177/500000),(128817/200000)), ((61979/500000),(384889/1000000)), ((125331/500000),(68857/125000)), ((481619/1000000),(78253/100000)), ((148127/200000),1), ((68381/500000),(484977/1000000)), ((15457/125000),(45191/100000)), ((353631/500000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(174779/200000)⟩, ⟨20,3,true,(132999/250000)⟩, ⟨0,11,true,(68381/500000)⟩, ⟨1,0,false,(464881/1000000)⟩, ⟨1,5,true,(535119/1000000)⟩, ⟨2,4,true,(545641/1000000)⟩, ⟨2,12,false,(45191/100000)⟩, ⟨3,11,false,(484977/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61979/500000),(464881/1000000)), ((15457/125000),(461263/1000000)), ((566563/1000000),(218459/250000)), ((132999/250000),(174779/200000)), ((545641/1000000),(174779/200000)), ((535119/1000000),(438021/500000)), ((177177/500000),(644019/1000000)), ((12397/100000),(384889/1000000)), ((15667/62500),(550773/1000000)), ((481619/1000000),(97813/125000)), ((370407/500000),1), ((68381/500000),(484977/1000000)), ((15457/125000),(45191/100000)), ((707319/1000000),1)]
def cutGroup4 : List Cut := [⟨4,2,false,(218459/250000)⟩, ⟨4,10,true,(370407/500000)⟩, ⟨5,13,true,(707319/1000000)⟩, ⟨6,7,true,(12397/100000)⟩, ⟨7,6,false,(644019/1000000)⟩, ⟨8,8,true,(15667/62500)⟩, ⟨9,9,false,(97813/125000)⟩, ⟨10,8,false,(550773/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12397/100000),(464881/1000000)), ((15457/125000),(11529/25000)), ((283301/500000),(218459/250000)), ((132999/250000),(174779/200000)), ((545641/1000000),(218459/250000)), ((535119/1000000),(87603/100000)), ((354393/1000000),(644019/1000000)), ((12397/100000),(48103/125000)), ((15667/62500),(550773/1000000)), ((96333/200000),(97813/125000)), ((370407/500000),1), ((68381/500000),(484977/1000000)), ((15457/125000),(45191/100000)), ((707319/1000000),1)]
def cutGroup5 : List Cut := [⟨10,9,true,(96333/200000)⟩, ⟨11,7,false,(48103/125000)⟩, ⟨12,1,false,(11529/25000)⟩, ⟨12,6,true,(354393/1000000)⟩, ⟨13,4,false,(218459/250000)⟩, ⟨14,0,true,(12397/100000)⟩, ⟨15,5,false,(87603/100000)⟩, ⟨18,2,true,(283301/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12397/100000),(464841/1000000)), ((15457/125000),(11529/25000)), ((283301/500000),(109227/125000)), ((133011/250000),(218459/250000)), ((545641/1000000),(218459/250000)), ((535159/1000000),(87603/100000)), ((354393/1000000),(644019/1000000)), ((12397/100000),(48103/125000)), ((15667/62500),(550773/1000000)), ((96333/200000),(97813/125000)), ((370407/500000),1), ((68409/500000),(242459/500000)), ((15457/125000),(90369/200000)), ((707319/1000000),1)]
def cutGroup6 : List Cut := [⟨19,3,false,(218459/250000)⟩, ⟨20,3,true,(133011/250000)⟩, ⟨0,11,true,(68409/500000)⟩, ⟨1,0,false,(464841/1000000)⟩, ⟨1,5,true,(535159/1000000)⟩, ⟨2,12,false,(90369/200000)⟩, ⟨3,11,false,(242459/500000)⟩, ⟨4,2,false,(109227/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12397/100000),(464841/1000000)), ((15457/125000),(230561/500000)), ((283301/500000),(109227/125000)), ((133011/250000),(218459/250000)), ((545641/1000000),(218459/250000)), ((535159/1000000),(87603/100000)), ((354393/1000000),(643999/1000000)), ((12397/100000),(384771/1000000)), ((15667/62500),(275351/500000)), ((240849/500000),(782481/1000000)), ((740887/1000000),1), ((68409/500000),(242459/500000)), ((15457/125000),(90369/200000)), ((141473/200000),1)]
def cutGroup7 : List Cut := [⟨4,10,true,(740887/1000000)⟩, ⟨5,13,true,(141473/200000)⟩, ⟨7,6,false,(643999/1000000)⟩, ⟨9,9,false,(782481/1000000)⟩, ⟨10,8,false,(275351/500000)⟩, ⟨10,9,true,(240849/500000)⟩, ⟨11,7,false,(384771/1000000)⟩, ⟨12,1,false,(230561/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,6,true,(354409/1000000)⟩, ⟨13,4,false,(109227/125000)⟩, ⟨18,2,true,(283309/500000)⟩, ⟨19,3,false,(109227/125000)⟩, ⟨20,3,true,(66507/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmmp
