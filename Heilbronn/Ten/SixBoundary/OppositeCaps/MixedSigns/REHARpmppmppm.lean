module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppm

/-! The scalar contradiction of the HA/RE route Rpmppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmppm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5345332535351/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20706750450057/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1111044081651/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2615226809109/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((21202225123803/1380500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5783803440891/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨689, false, (2063309344616951/3150050000000000)⟩, ⟨369, false, (7811861241701/12550000000000)⟩, ⟨139, false, (1340384556447/2008000000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨17, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4043614263163/15687500000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (2063309344616951/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((2063309344616951/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (7811861241701/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((7811861241701/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1340384556447/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1340384556447/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10468752189/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10468752189/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (28468039/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((28468039/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (4043614263163/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4043614263163/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (683005140683/2761000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-683005140683/2761000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 2 3 1 7 9
def clause : Clause := [[(-1,[137, 29]), (-1,[179, 23]), (-1,[379, 12]), (1,[139, 27])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 0 5 6 9
def clause : Clause := [[(-1,[56, 239]), (-1,[569, 23]), (-1,[69, 235]), (1,[59, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (1,[147, 39]), (-1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (9,5,4,8,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [[(-1,[23, 139]), (-1,[13, 239]), (1,[39, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 3 5 9
def clause : Clause := [[(-1,[235, 69]), (-1,[359, 26]), (1,[259, 36]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (-1,[259, 47]), (1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(1,[23]), (1,[39]), (-1,[29]), (-1,[239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(1,[26, 136]), (-1,[36, 126]), (-1,[16, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 3 4 5 9
def clause : Clause := [[(-1,[345, 69]), (-1,[459, 36]), (1,[359, 46]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (1,[589, 46]), (-1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(1,[36, 679]), (-1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 9 5 4 8 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 65, 39], ⟨36, false, (458841/1000000)⟩⟩, ⟨.polynomial 1, [17, 65, 38], ⟨37, false, (458841/1000000)⟩⟩, ⟨.polynomial 2, [84, 69, 83, 80, 19], ⟨29, true, (153241/500000)⟩⟩, ⟨.polynomial 2, [85, 70, 84, 81, 23], ⟨13, true, (356687/1000000)⟩⟩, ⟨.polynomial 3, [83, 69, 82, 76, 16], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 4, [77, 68, 76, 70, 17], ⟨68, true, (68553/500000)⟩⟩, ⟨.polynomial 5, [88, 52, 2, 68, 24], ⟨123, true, (84869/500000)⟩⟩, ⟨.polynomial 6, [89, 43, 85, 66, 15], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨123, true, (84869/500000)⟩, ⟨68, true, (68553/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨13, true, (356687/1000000)⟩, ⟨29, true, (153241/500000)⟩, ⟨37, false, (458841/1000000)⟩, ⟨36, false, (458841/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [0, 55, 86, 56, 27], ⟨389, true, (107283/1000000)⟩⟩, ⟨.polynomial 8, [58, 46, 56, 51, 11], ⟨347, true, (96019/1000000)⟩⟩, ⟨.polynomial 9, [91, 51, 77, 3, 27], ⟨129, true, (7093/50000)⟩⟩, ⟨.polynomial 10, [83, 50, 76, 56, 10], ⟨569, true, (56549/500000)⟩⟩, ⟨.polynomial 11, [80, 49, 76, 54, 10], ⟨179, true, (56549/500000)⟩⟩, ⟨.polynomial 12, [87, 38, 76, 46, 26], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [92, 46, 84, 61, 29], ⟨359, true, (79563/500000)⟩⟩, ⟨.polynomial 14, [79, 6, 78, 52, 31], ⟨789, true, (28427/250000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (28427/250000)⟩, ⟨359, true, (79563/500000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨179, true, (56549/500000)⟩, ⟨569, true, (56549/500000)⟩, ⟨129, true, (7093/50000)⟩, ⟨347, true, (96019/1000000)⟩, ⟨389, true, (107283/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [86, 2, 79, 48, 31], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 16, [59, 14, 4, 99, 54, 98, 19], ⟨27, true, (97327/1000000)⟩⟩, ⟨.polynomial 17, [75, 87, 53, 98, 74, 90, 23], ⟨46, true, (98251/1000000)⟩⟩, ⟨.polynomial 18, [76, 87, 54, 1, 72, 94, 26], ⟨57, true, (139991/1000000)⟩⟩, ⟨.polynomial 19, [13, 85, 71, 98, 81, 87, 40], ⟨136, true, (156899/1000000)⟩⟩, ⟨.polynomial 20, [77, 86, 72, 94, 76, 88, 41], ⟨146, true, (85459/500000)⟩⟩, ⟨.polynomial 21, [68, 87, 1, 92, 67, 89, 38], ⟨156, true, (28641/200000)⟩⟩, ⟨.polynomial 22, [95, 81, 11, 105, 88, 85, 35], ⟨236, true, (18913/200000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (18913/200000)⟩, ⟨156, true, (28641/200000)⟩, ⟨146, true, (85459/500000)⟩, ⟨136, true, (156899/1000000)⟩, ⟨57, true, (139991/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨27, true, (97327/1000000)⟩, ⟨589, true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [5, 13, 89, 80, 97, 75, 45], ⟨469, true, (19593/100000)⟩⟩, ⟨.polynomial 24, [66, 105, 92, 1, 103, 76, 42], ⟨269, true, (4701/31250)⟩⟩, ⟨.polynomial 25, [11, 8, 96, 86, 104, 78, 44], ⟨279, true, (120909/1000000)⟩⟩, ⟨.polynomial 26, [99, 68, 92, 73, 97, 6, 44], ⟨569, true, (180277/1000000)⟩⟩, ⟨.polynomial 27, [94, 69, 92, 7, 93, 70, 45], ⟨679, true, (23749/200000)⟩⟩, ⟨.polynomial 28, [105, 66, 97, 76, 104, 70, 45], ⟨147, true, (145529/1000000)⟩⟩, ⟨.polynomial 29, [96, 21, 53, 108, 24, 67, 31], ⟨78, true, (70101/500000)⟩⟩, ⟨.polynomial 30, [61, 22, 54, 78, 60, 68, 32], ⟨478, true, (94673/1000000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (94673/1000000)⟩, ⟨78, true, (70101/500000)⟩, ⟨147, true, (145529/1000000)⟩, ⟨679, true, (23749/200000)⟩, ⟨569, true, (180277/1000000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨269, true, (4701/31250)⟩, ⟨469, true, (19593/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [17, 107, 102, 22, 110, 66, 50], ⟨479, true, (30271/250000)⟩⟩, ⟨.polynomial 32, [115, 57, 91, 102, 111, 84, 53], ⟨136, true, (87409/500000)⟩⟩, ⟨.polynomial 33, [71, 28, 98, 74, 112, 57, 34], ⟨37, true, (9851/62500)⟩⟩, ⟨.polynomial 34, [117, 19, 93, 4, 32, 73, 51], ⟨278, true, (47057/500000)⟩⟩, ⟨.polynomial 35, [18, 111, 90], ⟨24, true, (283327/1000000)⟩⟩, ⟨.polynomial 36, [117, 102, 11], ⟨29, true, (21027/62500)⟩⟩, ⟨.polynomial 37, [33, 107, 4], ⟨13, true, (440247/1000000)⟩⟩, ⟨.polynomial 38, [34, 55, 104], ⟨369, false, (141353/250000)⟩⟩]
def state4 : List Endpoint := [⟨369, false, (141353/250000)⟩, ⟨13, true, (440247/1000000)⟩, ⟨29, true, (21027/62500)⟩, ⟨24, true, (283327/1000000)⟩, ⟨278, true, (47057/500000)⟩, ⟨37, true, (9851/62500)⟩, ⟨136, true, (87409/500000)⟩, ⟨479, true, (30271/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨369, false, (141353/250000)⟩, ⟨13, true, (440247/1000000)⟩, ⟨29, true, (21027/62500)⟩, ⟨24, true, (283327/1000000)⟩, ⟨278, true, (47057/500000)⟩, ⟨37, true, (9851/62500)⟩, ⟨136, true, (87409/500000)⟩, ⟨479, true, (30271/250000)⟩, ⟨478, true, (94673/1000000)⟩, ⟨78, true, (70101/500000)⟩, ⟨147, true, (145529/1000000)⟩, ⟨679, true, (23749/200000)⟩, ⟨569, true, (180277/1000000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨269, true, (4701/31250)⟩, ⟨469, true, (19593/100000)⟩, ⟨156, true, (28641/200000)⟩, ⟨146, true, (85459/500000)⟩, ⟨57, true, (139991/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨359, true, (79563/500000)⟩, ⟨179, true, (56549/500000)⟩, ⟨347, true, (96019/1000000)⟩, ⟨389, true, (107283/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (68553/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨139, false, (1340384556447/2008000000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨17, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4043614263163/15687500000000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5489635651/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 25, 27, 30, 31, 32, 34, 35, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 75, 77, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 96, 97, 99, 100, 102, 103, 105, 106, 107, 109, 112, 115, 117, 118, 119, 120, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [5, 42, 59], ⟨79, false, (23209/40000)⟩⟩, ⟨.polynomial 40, [20, 80, 18], ⟨14, true, (362169/1000000)⟩⟩, ⟨.polynomial 41, [21, 78, 17], ⟨49, true, (387181/1000000)⟩⟩, ⟨.polynomial 42, [83, 82, 19], ⟨15, true, (65841/200000)⟩⟩, ⟨.polynomial 43, [84, 80, 16], ⟨59, true, (366277/1000000)⟩⟩, ⟨.polynomial 44, [23, 14, 56], ⟨58, true, (373193/1000000)⟩⟩, ⟨.polynomial 45, [83, 82, 17], ⟨79, true, (60949/200000)⟩⟩, ⟨.polynomial 46, [33, 83, 43], ⟨689, false, (646389/1000000)⟩⟩]
def state5 : List Endpoint := [⟨689, false, (646389/1000000)⟩, ⟨79, true, (60949/200000)⟩, ⟨58, true, (373193/1000000)⟩, ⟨59, true, (366277/1000000)⟩, ⟨15, true, (65841/200000)⟩, ⟨49, true, (387181/1000000)⟩, ⟨14, true, (362169/1000000)⟩, ⟨79, false, (23209/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [81, 21, 67], ⟨239, true, (306909/1000000)⟩⟩, ⟨.polynomial 48, [78, 22, 16], ⟨249, true, (334993/1000000)⟩⟩, ⟨.polynomial 49, [78, 14, 61], ⟨258, true, (140057/500000)⟩⟩, ⟨.polynomial 50, [71, 70, 33], ⟨139, true, (149549/500000)⟩⟩, ⟨.polynomial 51, [66, 20, 61], ⟨468, true, (280673/1000000)⟩⟩, ⟨.polynomial 52, [99, 50], ⟨27, true, (49501/500000)⟩⟩, ⟨.polynomial 53, [1, 6], ⟨489, true, (103327/1000000)⟩⟩, ⟨.polynomial 54, [], ⟨23, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨489, true, (103327/1000000)⟩, ⟨27, true, (49501/500000)⟩, ⟨468, true, (280673/1000000)⟩, ⟨139, true, (149549/500000)⟩, ⟨258, true, (140057/500000)⟩, ⟨249, true, (334993/1000000)⟩, ⟨239, true, (306909/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 56, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [66, 87, 99, 4, 43, 90, 83], ⟨378, true, (46783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 86, 98, 104, 103, 93, 82], ⟨356, true, (386577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 87, 99, 105, 25, 93, 80], ⟨367, true, (21373/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 88, 100, 106, 104, 12, 9], ⟨369, true, (385511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [69, 89, 101, 107, 104, 93, 80], ⟨456, true, (41941/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [70, 90, 102, 108, 21, 93], ⟨146, true, (181617/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (181617/1000000)⟩, ⟨456, true, (41941/250000)⟩, ⟨369, true, (385511/1000000)⟩, ⟨367, true, (21373/200000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨378, true, (46783/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [71, 91, 103, 109, 21, 14, 79], ⟨469, true, (208051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [72, 92, 104, 110, 19, 14, 78], ⟨568, true, (143663/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [73, 93, 105, 111, 19, 39, 48], ⟨679, true, (155897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [72, 50, 108, 32, 107, 7, 4], ⟨567, true, (28067/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [71, 34, 107, 55, 24, 91], ⟨156, true, (40459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [71, 7, 105, 56, 71], ⟨36, false, (35233/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [72, 8, 106, 57, 25, 51], ⟨569, true, (46941/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [73, 90, 24, 36, 113, 97, 87], ⟨457, true, (56643/500000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (56643/500000)⟩, ⟨569, true, (46941/250000)⟩, ⟨36, false, (35233/100000)⟩, ⟨156, true, (40459/250000)⟩, ⟨567, true, (28067/200000)⟩, ⟨679, true, (155897/1000000)⟩, ⟨568, true, (143663/500000)⟩, ⟨469, true, (208051/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [74, 91, 25, 37, 29, 96], ⟨479, true, (67037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [75, 92, 26, 38, 108, 57], ⟨789, true, (117033/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [74, 5, 113, 114, 37, 105, 104], ⟨246, true, (308979/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 6, 114, 115, 116, 3, 45], ⟨467, true, (5163/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 1,9, false⟩, [76, 7, 115, 116, 18, 19], ⟨169, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [75, 6, 113, 117, 124, 111, 28], ⟨236, true, (149351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [76, 7, 114, 118, 82, 67], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [77, 8, 115, 119, 75, 59], ⟨689, false, (613807/1000000)⟩⟩]
def state9 : List Endpoint := [⟨689, false, (613807/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨236, true, (149351/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨467, true, (5163/50000)⟩, ⟨246, true, (308979/1000000)⟩, ⟨789, true, (117033/1000000)⟩, ⟨479, true, (67037/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨689, false, (613807/1000000)⟩, ⟨356, false, (735583/1000000)⟩, ⟨236, true, (149351/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨467, true, (5163/50000)⟩, ⟨246, true, (308979/1000000)⟩, ⟨789, true, (117033/1000000)⟩, ⟨479, true, (67037/500000)⟩, ⟨569, true, (46941/250000)⟩, ⟨36, false, (35233/100000)⟩, ⟨156, true, (40459/250000)⟩, ⟨567, true, (28067/200000)⟩, ⟨679, true, (155897/1000000)⟩, ⟨568, true, (143663/500000)⟩, ⟨469, true, (208051/1000000)⟩, ⟨146, true, (181617/1000000)⟩, ⟨369, true, (385511/1000000)⟩, ⟨367, true, (21373/200000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨378, true, (46783/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨489, true, (103327/1000000)⟩, ⟨468, true, (280673/1000000)⟩, ⟨139, true, (149549/500000)⟩, ⟨239, true, (306909/1000000)⟩, ⟨79, true, (60949/200000)⟩, ⟨59, true, (366277/1000000)⟩, ⟨79, false, (23209/40000)⟩, ⟨369, false, (141353/250000)⟩, ⟨13, true, (440247/1000000)⟩, ⟨29, true, (21027/62500)⟩, ⟨136, true, (87409/500000)⟩, ⟨78, true, (70101/500000)⟩, ⟨147, true, (145529/1000000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨269, true, (4701/31250)⟩, ⟨57, true, (139991/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨589, true, (55607/500000)⟩, ⟨359, true, (79563/500000)⟩, ⟨347, true, (96019/1000000)⟩, ⟨389, true, (107283/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (172429/1000000)⟩, ⟨139, false, (1340384556447/2008000000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 27, 28, 31, 33, 35, 39, 40, 41, 42, 46, 49, 50, 53, 54, 58, 59, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [27, 12, 81, 82, 42, 19, 41], ⟨368, true, (4837/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 7, 26, 33, 92, 81, 25], ⟨237, true, (7951/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [52, 72, 78, 0, 91, 45, 87], ⟨67, true, (10281/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [53, 73, 79, 1, 33, 90, 29], ⟨79, true, (96409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,6, false⟩, [54, 74, 80, 2, 79, 35, 14], ⟨167, true, (57367/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [55, 75, 81, 3, 40, 21, 13], ⟨679, true, (185773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [55, 73, 40, 4, 85, 80, 70], ⟨457, true, (12087/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 14, 41, 84, 87, 80, 48], ⟨378, true, (18903/200000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (18903/200000)⟩, ⟨457, true, (12087/100000)⟩, ⟨679, true, (185773/1000000)⟩, ⟨167, true, (57367/500000)⟩, ⟨79, true, (96409/250000)⟩, ⟨67, true, (10281/100000)⟩, ⟨237, true, (7951/62500)⟩, ⟨368, true, (4837/50000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [53, 41, 76, 48, 10, 13, 83], ⟨267, true, (15659/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [10, 20, 26, 79, 32, 72, 71], ⟨179, true, (132319/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [54, 0, 77, 78, 101, 100, 40], ⟨27, true, (38207/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 3,5, false⟩, [55, 1, 78, 79, 82, 50], ⟨357, true, (23991/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [40, 6, 79, 29, 69, 97, 38], ⟨57, false, (241071/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [41, 7, 80, 30, 86, 35, 34], ⟨478, true, (6291/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [42, 8, 81, 31, 83, 27, 52], ⟨578, true, (25681/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [15, 21, 9, 76, 58, 57, 102], ⟨37, true, (100983/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (100983/500000)⟩, ⟨578, true, (25681/200000)⟩, ⟨478, true, (6291/50000)⟩, ⟨57, false, (241071/500000)⟩, ⟨357, true, (23991/250000)⟩, ⟨27, true, (38207/250000)⟩, ⟨179, true, (132319/1000000)⟩, ⟨267, true, (15659/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [16, 22, 10, 77, 18, 96, 40], ⟨237, true, (68077/500000)⟩⟩, ⟨.polynomial 57, [43, 68], ⟨589, true, (1836/15625)⟩⟩, ⟨.polynomial 58, [15, 35], ⟨39, true, (28661/40000)⟩⟩, ⟨.polynomial 59, [16, 80], ⟨89, true, (35133/50000)⟩⟩, ⟨.polynomial 1, [75, 16, 87], ⟨37, false, (70441/200000)⟩⟩, ⟨.polynomial 1, [76, 5, 88], ⟨79, false, (4287/8000)⟩⟩, ⟨.polynomial 60, [59, 106, 37], ⟨14, true, (93217/250000)⟩⟩, ⟨.polynomial 61, [109, 55, 9], ⟨48, true, (179511/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (179511/500000)⟩, ⟨14, true, (93217/250000)⟩, ⟨79, false, (4287/8000)⟩, ⟨37, false, (70441/200000)⟩, ⟨89, true, (35133/50000)⟩, ⟨39, true, (28661/40000)⟩, ⟨589, true, (1836/15625)⟩, ⟨237, true, (68077/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (179511/500000)⟩, ⟨14, true, (93217/250000)⟩, ⟨79, false, (4287/8000)⟩, ⟨37, false, (70441/200000)⟩, ⟨89, true, (35133/50000)⟩, ⟨39, true, (28661/40000)⟩, ⟨589, true, (1836/15625)⟩, ⟨237, true, (68077/500000)⟩, ⟨37, true, (100983/500000)⟩, ⟨578, true, (25681/200000)⟩, ⟨478, true, (6291/50000)⟩, ⟨57, false, (241071/500000)⟩, ⟨357, true, (23991/250000)⟩, ⟨27, true, (38207/250000)⟩, ⟨179, true, (132319/1000000)⟩, ⟨267, true, (15659/125000)⟩, ⟨378, true, (18903/200000)⟩, ⟨457, true, (12087/100000)⟩, ⟨167, true, (57367/500000)⟩, ⟨79, true, (96409/250000)⟩, ⟨67, true, (10281/100000)⟩, ⟨368, true, (4837/50000)⟩, ⟨689, false, (613807/1000000)⟩, ⟨236, true, (149351/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨467, true, (5163/50000)⟩, ⟨569, true, (46941/250000)⟩, ⟨36, false, (35233/100000)⟩, ⟨156, true, (40459/250000)⟩, ⟨567, true, (28067/200000)⟩, ⟨469, true, (208051/1000000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨369, false, (141353/250000)⟩, ⟨13, true, (440247/1000000)⟩, ⟨29, true, (21027/62500)⟩, ⟨78, true, (70101/500000)⟩, ⟨279, true, (120909/1000000)⟩, ⟨57, true, (139991/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨389, true, (107283/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 32, 33, 34, 35, 38, 42, 44, 52, 53, 54, 56, 58, 60, 61, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [39, 73, 30], ⟨49, true, (199651/500000)⟩⟩, ⟨.polynomial 63, [77, 76, 29], ⟨15, true, (86959/250000)⟩⟩, ⟨.polynomial 64, [40, 38, 11], ⟨58, true, (204299/500000)⟩⟩, ⟨.polynomial 65, [79, 76, 29], ⟨59, true, (93441/250000)⟩⟩, ⟨.polynomial 66, [79, 24, 22], ⟨17, true, (19409/62500)⟩⟩, ⟨.polynomial 67, [7, 25, 78], ⟨679, false, (68013/200000)⟩⟩, ⟨.polynomial 68, [13, 75, 18], ⟨235, true, (162559/500000)⟩⟩, ⟨.polynomial 69, [14, 44, 68], ⟨239, true, (350063/1000000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (350063/1000000)⟩, ⟨235, true, (162559/500000)⟩, ⟨679, false, (68013/200000)⟩, ⟨17, true, (19409/62500)⟩, ⟨59, true, (93441/250000)⟩, ⟨58, true, (204299/500000)⟩, ⟨15, true, (86959/250000)⟩, ⟨49, true, (199651/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [78, 77, 25], ⟨245, true, (30687/100000)⟩⟩, ⟨.polynomial 71, [79, 24, 34], ⟨246, true, (80383/250000)⟩⟩, ⟨.polynomial 72, [72, 71, 24], ⟨139, true, (318319/1000000)⟩⟩, ⟨.polynomial 73, [36, 21, 67], ⟨468, true, (2013/6250)⟩⟩, ⟨.polynomial 74, [41, 21, 68], ⟨568, true, (18087/50000)⟩⟩, ⟨.polynomial 3, [91, 86, 18, 89, 60], ⟨36, true, (175603/1000000)⟩⟩, ⟨.polynomial 75, [34, 18, 87, 50, 16], ⟨68, true, (7957/50000)⟩⟩, ⟨.polynomial 76, [96, 4, 49, 7, 65], ⟨123, true, (110561/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (110561/500000)⟩, ⟨68, true, (7957/50000)⟩, ⟨36, true, (175603/1000000)⟩, ⟨568, true, (18087/50000)⟩, ⟨468, true, (2013/6250)⟩, ⟨139, true, (318319/1000000)⟩, ⟨246, true, (80383/250000)⟩, ⟨245, true, (30687/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [97, 56, 21, 88, 60], ⟨38, true, (50873/500000)⟩⟩, ⟨.polynomial 7, [0, 82, 22, 83, 70], ⟨389, true, (55591/500000)⟩⟩, ⟨.polynomial 77, [52, 34, 1, 80, 21], ⟨138, true, (145007/1000000)⟩⟩, ⟨.polynomial 11, [14, 80, 38, 81, 22], ⟨179, true, (91913/500000)⟩⟩, ⟨.polynomial 78, [56, 81, 39, 36, 23], ⟨789, true, (70253/500000)⟩⟩, ⟨.polynomial 79, [41, 0, 40, 77, 15], ⟨78, true, (147941/1000000)⟩⟩, ⟨.polynomial 12, [22, 28, 26, 81, 70], ⟨489, true, (61343/500000)⟩⟩, ⟨.polynomial 80, [58, 12, 97, 15, 73], ⟨129, true, (168081/1000000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (168081/1000000)⟩, ⟨489, true, (61343/500000)⟩, ⟨78, true, (147941/1000000)⟩, ⟨789, true, (70253/500000)⟩, ⟨179, true, (91913/500000)⟩, ⟨138, true, (145007/1000000)⟩, ⟨389, true, (55591/500000)⟩, ⟨38, true, (50873/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [29, 82, 20, 89, 73], ⟨359, true, (11847/62500)⟩⟩, ⟨.polynomial 15, [21, 2, 29, 83, 74], ⟨589, true, (13249/100000)⟩⟩, ⟨.polynomial 81, [19, 99, 1, 105, 18, 102, 53], ⟨259, true, (57063/250000)⟩⟩, ⟨.polynomial 17, [18, 102, 87, 106, 98, 103, 68], ⟨46, true, (101339/1000000)⟩⟩, ⟨.polynomial 82, [19, 47, 86, 41, 1, 105, 70], ⟨57, true, (175449/1000000)⟩⟩, ⟨.polynomial 83, [88, 48, 3, 106, 87, 7, 40], ⟨489, true, (128477/1000000)⟩⟩, ⟨.polynomial 19, [14, 103, 98, 35, 53, 104, 84], ⟨136, true, (178261/1000000)⟩⟩, ⟨.polynomial 20, [102, 104, 99, 30, 21, 105, 85], ⟨146, true, (98811/500000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (98811/500000)⟩, ⟨136, true, (178261/1000000)⟩, ⟨489, true, (128477/1000000)⟩, ⟨57, true, (175449/1000000)⟩, ⟨46, true, (101339/1000000)⟩, ⟨259, true, (57063/250000)⟩, ⟨589, true, (13249/100000)⟩, ⟨359, true, (11847/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, true, (98811/500000)⟩, ⟨136, true, (178261/1000000)⟩, ⟨489, true, (128477/1000000)⟩, ⟨57, true, (175449/1000000)⟩, ⟨46, true, (101339/1000000)⟩, ⟨589, true, (13249/100000)⟩, ⟨359, true, (11847/62500)⟩, ⟨129, true, (168081/1000000)⟩, ⟨789, true, (70253/500000)⟩, ⟨179, true, (91913/500000)⟩, ⟨138, true, (145007/1000000)⟩, ⟨389, true, (55591/500000)⟩, ⟨38, true, (50873/500000)⟩, ⟨68, true, (7957/50000)⟩, ⟨36, true, (175603/1000000)⟩, ⟨568, true, (18087/50000)⟩, ⟨468, true, (2013/6250)⟩, ⟨139, true, (318319/1000000)⟩, ⟨239, true, (350063/1000000)⟩, ⟨17, true, (19409/62500)⟩, ⟨59, true, (93441/250000)⟩, ⟨58, true, (204299/500000)⟩, ⟨15, true, (86959/250000)⟩, ⟨49, true, (199651/500000)⟩, ⟨48, true, (179511/500000)⟩, ⟨14, true, (93217/250000)⟩, ⟨79, false, (4287/8000)⟩, ⟨39, true, (28661/40000)⟩, ⟨237, true, (68077/500000)⟩, ⟨37, true, (100983/500000)⟩, ⟨27, true, (38207/250000)⟩, ⟨378, true, (18903/200000)⟩, ⟨457, true, (12087/100000)⟩, ⟨79, true, (96409/250000)⟩, ⟨67, true, (10281/100000)⟩, ⟨368, true, (4837/50000)⟩, ⟨689, false, (613807/1000000)⟩, ⟨236, true, (149351/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨356, true, (386577/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨369, false, (141353/250000)⟩, ⟨13, true, (440247/1000000)⟩, ⟨29, true, (21027/62500)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 45, 48, 49, 51, 52, 53, 54, 55, 56, 63, 64, 65, 66, 67, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [63, 72, 1, 20, 39, 73, 50], ⟨156, true, (182753/1000000)⟩⟩, ⟨.polynomial 23, [5, 8, 73, 71, 24, 68, 56], ⟨469, true, (114443/500000)⟩⟩, ⟨.polynomial 24, [19, 80, 75, 39, 29, 69, 53], ⟨269, true, (83433/500000)⟩⟩, ⟨.polynomial 84, [66, 33, 25, 31, 45, 71, 55], ⟨127, true, (193099/1000000)⟩⟩, ⟨.polynomial 25, [10, 34, 24, 32, 31, 72, 56], ⟨279, true, (167137/1000000)⟩⟩, ⟨.polynomial 26, [80, 22, 77, 68, 25, 6, 56], ⟨569, true, (220443/1000000)⟩⟩, ⟨.polynomial 85, [30, 66, 8, 35, 29, 37, 52], ⟨347, true, (27689/250000)⟩⟩, ⟨.polynomial 86, [28, 67, 12, 36, 27, 38, 53], ⟨357, true, (114187/1000000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (114187/1000000)⟩, ⟨347, true, (27689/250000)⟩, ⟨569, true, (220443/1000000)⟩, ⟨279, true, (167137/1000000)⟩, ⟨127, true, (193099/1000000)⟩, ⟨269, true, (83433/500000)⟩, ⟨469, true, (114443/500000)⟩, ⟨156, true, (182753/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [33, 68, 27, 72, 84, 25, 58], ⟨147, true, (169829/1000000)⟩⟩, ⟨.polynomial 29, [43, 20, 65, 36, 22, 69, 50], ⟨78, true, (164247/1000000)⟩⟩, ⟨.polynomial 31, [16, 86, 30, 3, 37, 42, 62], ⟨479, true, (20769/125000)⟩⟩, ⟨.polynomial 32, [91, 68, 29, 85, 38, 78, 65], ⟨136, true, (38033/200000)⟩⟩, ⟨.polynomial 87, [1, 47, 72, 28, 76, 68, 48], ⟨347, true, (56233/500000)⟩⟩, ⟨.polynomial 88, [53, 56, 63], ⟨239, false, (743409/1000000)⟩⟩, ⟨.polynomial 36, [92, 86, 11], ⟨29, true, (176433/500000)⟩⟩, ⟨.polynomial 89, [44, 91, 2], ⟨34, true, (50929/125000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (50929/125000)⟩, ⟨29, true, (176433/500000)⟩, ⟨239, false, (743409/1000000)⟩, ⟨347, true, (56233/500000)⟩, ⟨136, true, (38033/200000)⟩, ⟨479, true, (20769/125000)⟩, ⟨78, true, (164247/1000000)⟩, ⟨147, true, (169829/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [30, 90, 4], ⟨13, true, (28673/62500)⟩⟩, ⟨.polynomial 38, [31, 67, 89], ⟨369, false, (281119/500000)⟩⟩, ⟨.polynomial 40, [22, 92, 18], ⟨14, true, (391961/1000000)⟩⟩, ⟨.polynomial 41, [23, 91, 17], ⟨49, true, (16929/40000)⟩⟩, ⟨.polynomial 43, [95, 92, 14], ⟨59, true, (406443/1000000)⟩⟩, ⟨.polynomial 90, [49, 89, 13], ⟨235, true, (343341/1000000)⟩⟩, ⟨.polynomial 47, [50, 17, 82], ⟨239, true, (396291/1000000)⟩⟩, ⟨.polynomial 91, [11, 5, 61], ⟨139, false, (585987/1000000)⟩⟩]
def state19 : List Endpoint := [⟨139, false, (585987/1000000)⟩, ⟨239, true, (396291/1000000)⟩, ⟨235, true, (343341/1000000)⟩, ⟨59, true, (406443/1000000)⟩, ⟨49, true, (16929/40000)⟩, ⟨14, true, (391961/1000000)⟩, ⟨369, false, (281119/500000)⟩, ⟨13, true, (28673/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [85, 84, 33], ⟨139, true, (184913/500000)⟩⟩, ⟨.polynomial 53, [41, 61], ⟨489, true, (128829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [81, 93, 100, 104, 103, 4, 89], ⟨356, true, (211653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [82, 94, 101, 105, 56, 55, 88], ⟨367, true, (125641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [83, 95, 102, 106, 55, 5, 3], ⟨369, true, (449899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [84, 96, 103, 107, 62, 24, 38], ⟨679, true, (217603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [80, 1, 102, 44, 80], ⟨36, false, (143971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, true⟩, [81, 2, 103, 45, 15, 80], ⟨46, false, (122639/500000)⟩⟩]
def state20 : List Endpoint := [⟨46, false, (122639/500000)⟩, ⟨36, false, (143971/500000)⟩, ⟨679, true, (217603/1000000)⟩, ⟨369, true, (449899/1000000)⟩, ⟨367, true, (125641/1000000)⟩, ⟨356, true, (211653/500000)⟩, ⟨489, true, (128829/1000000)⟩, ⟨139, true, (184913/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨46, false, (122639/500000)⟩, ⟨36, false, (143971/500000)⟩, ⟨679, true, (217603/1000000)⟩, ⟨369, true, (449899/1000000)⟩, ⟨367, true, (125641/1000000)⟩, ⟨356, true, (211653/500000)⟩, ⟨489, true, (128829/1000000)⟩, ⟨139, true, (184913/500000)⟩, ⟨139, false, (585987/1000000)⟩, ⟨239, true, (396291/1000000)⟩, ⟨235, true, (343341/1000000)⟩, ⟨59, true, (406443/1000000)⟩, ⟨49, true, (16929/40000)⟩, ⟨14, true, (391961/1000000)⟩, ⟨369, false, (281119/500000)⟩, ⟨13, true, (28673/62500)⟩, ⟨29, true, (176433/500000)⟩, ⟨239, false, (743409/1000000)⟩, ⟨136, true, (38033/200000)⟩, ⟨78, true, (164247/1000000)⟩, ⟨147, true, (169829/1000000)⟩, ⟨357, true, (114187/1000000)⟩, ⟨279, true, (167137/1000000)⟩, ⟨127, true, (193099/1000000)⟩, ⟨269, true, (83433/500000)⟩, ⟨156, true, (182753/1000000)⟩, ⟨57, true, (175449/1000000)⟩, ⟨46, true, (101339/1000000)⟩, ⟨589, true, (13249/100000)⟩, ⟨359, true, (11847/62500)⟩, ⟨789, true, (70253/500000)⟩, ⟨179, true, (91913/500000)⟩, ⟨138, true, (145007/1000000)⟩, ⟨389, true, (55591/500000)⟩, ⟨38, true, (50873/500000)⟩, ⟨36, true, (175603/1000000)⟩, ⟨568, true, (18087/50000)⟩, ⟨468, true, (2013/6250)⟩, ⟨79, false, (4287/8000)⟩, ⟨39, true, (28661/40000)⟩, ⟨27, true, (38207/250000)⟩, ⟨79, true, (96409/250000)⟩, ⟨67, true, (10281/100000)⟩, ⟨169, false, (106957/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 27, 28, 29, 31, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 58, 59, 62, 65, 66, 70, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 111, 112] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,9, false⟩, [51, 3, 72, 35, 12, 65], ⟨469, true, (51373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [52, 4, 73, 36, 12, 30], ⟨569, true, (48261/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [50, 0, 74, 77, 80, 12, 11], ⟨236, true, (171013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [51, 1, 75, 78, 50, 31], ⟨689, false, (610809/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [42, 6, 76, 46, 44, 20], ⟨26, true, (94221/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,1, true⟩, [43, 7, 77, 47, 57, 67, 12], ⟨136, false, (41467/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 36, 47, 25, 84, 77, 15], ⟨237, true, (149833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 28, 76, 0, 2, 42, 82], ⟨67, true, (103387/1000000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (103387/1000000)⟩, ⟨237, true, (149833/1000000)⟩, ⟨136, false, (41467/125000)⟩, ⟨26, true, (94221/1000000)⟩, ⟨689, false, (610809/1000000)⟩, ⟨236, true, (171013/1000000)⟩, ⟨569, true, (48261/200000)⟩, ⟨469, true, (51373/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [54, 29, 77, 1, 24, 47, 19], ⟨79, true, (408441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,6, false⟩, [55, 30, 78, 2, 77, 27, 34], ⟨167, true, (6143/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 30, 33, 80, 81, 76, 42], ⟨378, true, (49259/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [19, 42, 72, 73, 89, 88, 27], ⟨27, true, (163761/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [26, 14, 73, 16, 65, 87, 23], ⟨57, false, (214719/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [27, 15, 74, 17, 79, 50, 19], ⟨478, true, (69449/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 16, 75, 18, 77, 50, 42], ⟨578, true, (146277/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 45, 17, 72, 50, 49, 54], ⟨37, true, (212339/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (212339/1000000)⟩, ⟨578, true, (146277/1000000)⟩, ⟨478, true, (69449/500000)⟩, ⟨57, false, (214719/500000)⟩, ⟨27, true, (163761/1000000)⟩, ⟨378, true, (49259/500000)⟩, ⟨167, true, (6143/50000)⟩, ⟨79, true, (408441/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 46, 18, 73, 13, 87, 25], ⟨237, true, (157123/1000000)⟩⟩, ⟨.polynomial 58, [9, 21], ⟨39, true, (367939/500000)⟩⟩, ⟨.polynomial 92, [13, 90, 42], ⟨29, true, (354087/1000000)⟩⟩, ⟨.polynomial 1, [70, 10, 80], ⟨37, false, (1647/5000)⟩⟩, ⟨.polynomial 1, [71, 4, 81], ⟨79, false, (262751/500000)⟩⟩, ⟨.polynomial 61, [97, 40, 7], ⟨48, true, (79229/200000)⟩⟩, ⟨.polynomial 62, [49, 94, 21], ⟨49, true, (112801/250000)⟩⟩, ⟨.polynomial 64, [49, 42, 8], ⟨58, true, (485973/1000000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (485973/1000000)⟩, ⟨49, true, (112801/250000)⟩, ⟨48, true, (79229/200000)⟩, ⟨79, false, (262751/500000)⟩, ⟨37, false, (1647/5000)⟩, ⟨29, true, (354087/1000000)⟩, ⟨39, true, (367939/500000)⟩, ⟨237, true, (157123/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨58, true, (485973/1000000)⟩, ⟨49, true, (112801/250000)⟩, ⟨48, true, (79229/200000)⟩, ⟨79, false, (262751/500000)⟩, ⟨37, false, (1647/5000)⟩, ⟨29, true, (354087/1000000)⟩, ⟨39, true, (367939/500000)⟩, ⟨237, true, (157123/1000000)⟩, ⟨37, true, (212339/1000000)⟩, ⟨57, false, (214719/500000)⟩, ⟨27, true, (163761/1000000)⟩, ⟨378, true, (49259/500000)⟩, ⟨167, true, (6143/50000)⟩, ⟨67, true, (103387/1000000)⟩, ⟨136, false, (41467/125000)⟩, ⟨236, true, (171013/1000000)⟩, ⟨569, true, (48261/200000)⟩, ⟨46, false, (122639/500000)⟩, ⟨36, false, (143971/500000)⟩, ⟨679, true, (217603/1000000)⟩, ⟨369, true, (449899/1000000)⟩, ⟨356, true, (211653/500000)⟩, ⟨139, true, (184913/500000)⟩, ⟨14, true, (391961/1000000)⟩, ⟨369, false, (281119/500000)⟩, ⟨13, true, (28673/62500)⟩, ⟨239, false, (743409/1000000)⟩, ⟨78, true, (164247/1000000)⟩, ⟨279, true, (167137/1000000)⟩, ⟨589, true, (13249/100000)⟩, ⟨789, true, (70253/500000)⟩, ⟨389, true, (55591/500000)⟩, ⟨169, false, (106957/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29, 31, 37, 38, 39, 41, 43, 46, 52, 54, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [63, 60, 16], ⟨59, true, (85461/200000)⟩⟩, ⟨.polynomial 66, [63, 14, 13], ⟨17, true, (319247/1000000)⟩⟩, ⟨.polynomial 67, [15, 62, 21], ⟨79, true, (41399/100000)⟩⟩, ⟨.polynomial 67, [6, 16, 63], ⟨679, false, (65823/200000)⟩⟩, ⟨.polynomial 93, [31, 1, 34], ⟨89, true, (718743/1000000)⟩⟩, ⟨.polynomial 69, [12, 33, 55], ⟨239, true, (20863/50000)⟩⟩, ⟨.polynomial 94, [14, 66, 12, 19, 9], ⟨36, true, (91177/500000)⟩⟩, ⟨.polynomial 75, [20, 2, 67, 34, 10], ⟨68, true, (21309/125000)⟩⟩]
def state24 : List Endpoint := [⟨68, true, (21309/125000)⟩, ⟨36, true, (91177/500000)⟩, ⟨239, true, (20863/50000)⟩, ⟨89, true, (718743/1000000)⟩, ⟨679, false, (65823/200000)⟩, ⟨79, true, (41399/100000)⟩, ⟨17, true, (319247/1000000)⟩, ⟨59, true, (85461/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [73, 30, 33, 2, 48], ⟨123, true, (67949/250000)⟩⟩, ⟨.polynomial 6, [74, 40, 15, 68, 35], ⟨38, true, (52983/500000)⟩⟩, ⟨.polynomial 7, [0, 63, 16, 64, 53], ⟨389, true, (57313/500000)⟩⟩, ⟨.polynomial 77, [36, 22, 1, 62, 15], ⟨138, true, (167127/1000000)⟩⟩, ⟨.polynomial 95, [5, 68, 74, 27, 26], ⟨26, true, (12383/125000)⟩⟩, ⟨.polynomial 10, [76, 33, 73, 34, 31], ⟨569, true, (282029/1000000)⟩⟩, ⟨.polynomial 11, [12, 64, 11, 65, 18], ⟨179, true, (41403/200000)⟩⟩, ⟨.polynomial 78, [42, 65, 12, 26, 19], ⟨789, true, (170189/1000000)⟩⟩]
def state25 : List Endpoint := [⟨789, true, (170189/1000000)⟩, ⟨179, true, (41403/200000)⟩, ⟨569, true, (282029/1000000)⟩, ⟨26, true, (12383/125000)⟩, ⟨138, true, (167127/1000000)⟩, ⟨389, true, (57313/500000)⟩, ⟨38, true, (52983/500000)⟩, ⟨123, true, (67949/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [29, 0, 13, 62, 12], ⟨78, true, (85223/500000)⟩⟩, ⟨.polynomial 12, [19, 46, 12, 66, 55], ⟨489, true, (68071/500000)⟩⟩, ⟨.polynomial 96, [73, 78, 66, 11, 71, 81, 35], ⟨359, true, (41953/200000)⟩⟩, ⟨.polynomial 97, [68, 79, 1, 82, 67, 11, 36], ⟨589, true, (75759/500000)⟩⟩, ⟨.polynomial 83, [69, 17, 0, 84, 68, 3, 29], ⟨489, true, (159379/1000000)⟩⟩, ⟨.polynomial 19, [12, 81, 77, 27, 36, 82, 65], ⟨136, true, (96649/500000)⟩⟩, ⟨.polynomial 21, [74, 82, 0, 21, 43, 83, 62], ⟨156, true, (41217/200000)⟩⟩, ⟨.polynomial 24, [45, 10, 84, 38, 29, 79, 64], ⟨269, true, (183301/1000000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (183301/1000000)⟩, ⟨156, true, (41217/200000)⟩, ⟨136, true, (96649/500000)⟩, ⟨489, true, (159379/1000000)⟩, ⟨589, true, (75759/500000)⟩, ⟨359, true, (41953/200000)⟩, ⟨489, true, (68071/500000)⟩, ⟨78, true, (85223/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [5, 34, 23, 31, 30, 81, 66], ⟨279, true, (193871/1000000)⟩⟩, ⟨.polynomial 85, [27, 75, 4, 33, 26, 36, 61], ⟨347, true, (131359/1000000)⟩⟩, ⟨.polynomial 86, [26, 76, 6, 34, 25, 37, 62], ⟨357, true, (136299/1000000)⟩⟩, ⟨.polynomial 28, [50, 77, 25, 80, 91, 49, 67], ⟨147, true, (180323/1000000)⟩⟩, ⟨.polynomial 29, [41, 17, 74, 34, 20, 78, 52], ⟨78, true, (170997/1000000)⟩⟩, ⟨.polynomial 32, [94, 76, 23, 91, 35, 85, 73], ⟨136, true, (204359/1000000)⟩⟩, ⟨.polynomial 98, [95, 15, 24, 28, 35, 81, 70], ⟨127, true, (223137/1000000)⟩⟩, ⟨.polynomial 88, [64, 36, 71], ⟨239, false, (362877/500000)⟩⟩]
def state27 : List Endpoint := [⟨239, false, (362877/500000)⟩, ⟨127, true, (223137/1000000)⟩, ⟨136, true, (204359/1000000)⟩, ⟨78, true, (170997/1000000)⟩, ⟨147, true, (180323/1000000)⟩, ⟨357, true, (136299/1000000)⟩, ⟨347, true, (131359/1000000)⟩, ⟨279, true, (193871/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨239, false, (362877/500000)⟩, ⟨127, true, (223137/1000000)⟩, ⟨136, true, (204359/1000000)⟩, ⟨78, true, (170997/1000000)⟩, ⟨147, true, (180323/1000000)⟩, ⟨357, true, (136299/1000000)⟩, ⟨347, true, (131359/1000000)⟩, ⟨279, true, (193871/1000000)⟩, ⟨269, true, (183301/1000000)⟩, ⟨156, true, (41217/200000)⟩, ⟨359, true, (41953/200000)⟩, ⟨789, true, (170189/1000000)⟩, ⟨179, true, (41403/200000)⟩, ⟨569, true, (282029/1000000)⟩, ⟨26, true, (12383/125000)⟩, ⟨138, true, (167127/1000000)⟩, ⟨389, true, (57313/500000)⟩, ⟨38, true, (52983/500000)⟩, ⟨36, true, (91177/500000)⟩, ⟨79, true, (41399/100000)⟩, ⟨79, false, (262751/500000)⟩, ⟨39, true, (367939/500000)⟩, ⟨237, true, (157123/1000000)⟩, ⟨37, true, (212339/1000000)⟩, ⟨27, true, (163761/1000000)⟩, ⟨67, true, (103387/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 16, 17, 18, 19, 20, 21, 22, 25, 29, 35, 38, 39, 40, 42, 45, 64, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 99, [14, 48, 43], ⟨12, true, (35633/125000)⟩⟩, ⟨.polynomial 36, [15, 48, 9], ⟨29, true, (75073/200000)⟩⟩, ⟨.polynomial 89, [25, 52, 8], ⟨34, true, (218349/500000)⟩⟩, ⟨.polynomial 37, [21, 51, 5], ⟨13, true, (479713/1000000)⟩⟩, ⟨.polynomial 38, [22, 36, 51], ⟨369, false, (555487/1000000)⟩⟩, ⟨.polynomial 39, [37, 24, 43], ⟨37, false, (323851/1000000)⟩⟩, ⟨.polynomial 42, [55, 54, 15], ⟨15, true, (78417/200000)⟩⟩, ⟨.polynomial 43, [56, 54, 20], ⟨59, true, (468029/1000000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (468029/1000000)⟩, ⟨15, true, (78417/200000)⟩, ⟨37, false, (323851/1000000)⟩, ⟨369, false, (555487/1000000)⟩, ⟨13, true, (479713/1000000)⟩, ⟨34, true, (218349/500000)⟩, ⟨29, true, (75073/200000)⟩, ⟨12, true, (35633/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 100, [11, 27, 37], ⟨789, false, (72877/250000)⟩⟩, ⟨.polynomial 90, [31, 53, 14], ⟨235, true, (193211/500000)⟩⟩, ⟨.polynomial 47, [32, 17, 48], ⟨239, true, (221997/500000)⟩⟩, ⟨.polynomial 91, [13, 6, 37], ⟨139, false, (282521/500000)⟩⟩, ⟨.polynomial 50, [51, 50, 24], ⟨139, true, (78603/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [48, 56, 61, 27, 36, 35, 52], ⟨367, true, (132367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 57, 62, 28, 35, 3, 1], ⟨369, true, (19101/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [50, 58, 63, 29, 34, 22, 27], ⟨679, true, (61027/250000)⟩⟩]
def state29 : List Endpoint := [⟨679, true, (61027/250000)⟩, ⟨369, true, (19101/40000)⟩, ⟨367, true, (132367/1000000)⟩, ⟨139, true, (78603/200000)⟩, ⟨139, false, (282521/500000)⟩, ⟨239, true, (221997/500000)⟩, ⟨235, true, (193211/500000)⟩, ⟨789, false, (72877/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,4, true⟩, [48, 1, 63, 34, 13, 47], ⟨46, false, (107047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, false⟩, [49, 2, 64, 35, 9, 27], ⟨569, true, (292479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [48, 0, 65, 67, 69, 8, 7], ⟨236, true, (36761/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,2, false⟩, [39, 3, 66, 44, 43, 17], ⟨26, true, (10283/100000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,1, true⟩, [40, 4, 67, 45, 53, 59, 7], ⟨136, false, (319563/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [41, 5, 68, 46, 15, 59], ⟨367, false, (184527/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 8,9, true⟩, [42, 6, 69, 47, 51, 13], ⟨689, false, (300263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 34, 42, 26, 74, 69, 12], ⟨237, true, (40369/250000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (40369/250000)⟩, ⟨689, false, (300263/500000)⟩, ⟨367, false, (184527/1000000)⟩, ⟨136, false, (319563/1000000)⟩, ⟨26, true, (10283/100000)⟩, ⟨236, true, (36761/200000)⟩, ⟨569, true, (292479/1000000)⟩, ⟨46, false, (107047/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [52, 29, 68, 0, 23, 20, 17], ⟨17, true, (66411/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [53, 30, 69, 1, 5, 43, 74], ⟨67, true, (21163/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [54, 31, 70, 2, 24, 47, 18], ⟨79, true, (219881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 31, 28, 72, 73, 68, 42], ⟨378, true, (20173/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [16, 40, 66, 67, 79, 27, 26], ⟨27, true, (85543/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [6, 40, 13, 65, 47, 46, 50], ⟨37, true, (45033/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [7, 41, 14, 66, 11, 76, 19], ⟨237, true, (17309/100000)⟩⟩, ⟨.polynomial 1, [1, 4, 69], ⟨39, true, (757927/1000000)⟩⟩]
def state31 : List Endpoint := [⟨39, true, (757927/1000000)⟩, ⟨237, true, (17309/100000)⟩, ⟨37, true, (45033/200000)⟩, ⟨27, true, (85543/500000)⟩, ⟨378, true, (20173/200000)⟩, ⟨79, true, (219881/500000)⟩, ⟨67, true, (21163/200000)⟩, ⟨17, true, (66411/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨39, true, (757927/1000000)⟩, ⟨237, true, (17309/100000)⟩, ⟨37, true, (45033/200000)⟩, ⟨27, true, (85543/500000)⟩, ⟨378, true, (20173/200000)⟩, ⟨79, true, (219881/500000)⟩, ⟨67, true, (21163/200000)⟩, ⟨17, true, (66411/200000)⟩, ⟨689, false, (300263/500000)⟩, ⟨367, false, (184527/1000000)⟩, ⟨136, false, (319563/1000000)⟩, ⟨236, true, (36761/200000)⟩, ⟨569, true, (292479/1000000)⟩, ⟨46, false, (107047/500000)⟩, ⟨679, true, (61027/250000)⟩, ⟨369, true, (19101/40000)⟩, ⟨367, true, (132367/1000000)⟩, ⟨239, false, (362877/500000)⟩, ⟨279, true, (193871/1000000)⟩, ⟨789, true, (170189/1000000)⟩, ⟨389, true, (57313/500000)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (683005140683/2761000000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 32, 39, 43, 48, 61, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 83] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [22, 5, 27], ⟨37, false, (298079/1000000)⟩⟩, ⟨.polynomial 1, [23, 3, 28], ⟨79, false, (128169/250000)⟩⟩, ⟨.polynomial 65, [38, 36, 14], ⟨59, true, (478479/1000000)⟩⟩, ⟨.polynomial 67, [9, 37, 17], ⟨79, true, (442923/1000000)⟩⟩, ⟨.polynomial 67, [2, 10, 38], ⟨679, false, (313861/1000000)⟩⟩, ⟨.polynomial 69, [6, 23, 32], ⟨239, true, (459961/1000000)⟩⟩, ⟨.polynomial 101, [31, 20, 25], ⟨689, true, (507297/1000000)⟩⟩, ⟨.polynomial 94, [9, 41, 7, 13, 5], ⟨36, true, (197279/1000000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (197279/1000000)⟩, ⟨689, true, (507297/1000000)⟩, ⟨239, true, (459961/1000000)⟩, ⟨679, false, (313861/1000000)⟩, ⟨79, true, (442923/1000000)⟩, ⟨59, true, (478479/1000000)⟩, ⟨79, false, (128169/250000)⟩, ⟨37, false, (298079/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [45, 28, 8, 41, 25], ⟨38, true, (111811/1000000)⟩⟩, ⟨.polynomial 102, [1, 13, 0, 25, 8], ⟨368, true, (116407/1000000)⟩⟩, ⟨.polynomial 95, [2, 41, 45, 21, 20], ⟨26, true, (110903/1000000)⟩⟩, ⟨.polynomial 103, [17, 26, 45, 27, 6], ⟨36, true, (100107/500000)⟩⟩, ⟨.polynomial 104, [18, 5, 46, 37, 7], ⟨68, true, (99293/500000)⟩⟩, ⟨.polynomial 11, [20, 40, 9, 41, 12], ⟨179, true, (241791/1000000)⟩⟩, ⟨.polynomial 105, [16, 39, 20, 18, 23], ⟨78, true, (171321/1000000)⟩⟩, ⟨.polynomial 78, [0, 42, 11, 19, 14], ⟨789, true, (203329/1000000)⟩⟩]
def state33 : List Endpoint := [⟨789, true, (203329/1000000)⟩, ⟨78, true, (171321/1000000)⟩, ⟨179, true, (241791/1000000)⟩, ⟨68, true, (99293/500000)⟩, ⟨36, true, (100107/500000)⟩, ⟨26, true, (110903/1000000)⟩, ⟨368, true, (116407/1000000)⟩, ⟨38, true, (111811/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [22, 0, 12, 41, 11], ⟨78, true, (12487/62500)⟩⟩, ⟨.polynomial 96, [47, 51, 43, 5, 46, 53, 30], ⟨359, true, (248077/1000000)⟩⟩, ⟨.polynomial 106, [1, 12, 2, 55, 14, 51, 39], ⟨237, true, (34683/200000)⟩⟩, ⟨.polynomial 25, [1, 22, 16, 0, 19, 51, 42], ⟨279, true, (223509/1000000)⟩⟩, ⟨.polynomial 33, [47, 7, 16, 10, 20, 45, 28], ⟨37, true, (116993/500000)⟩⟩, ⟨.polynomial 38, [9, 55, 36], ⟨39, true, (770739/1000000)⟩⟩, ⟨.polynomial 100, [5, 43, 6], ⟨79, false, (236687/500000)⟩⟩, ⟨.polynomial 47, [4, 3, 50], ⟨239, true, (122481/250000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (122481/250000)⟩, ⟨79, false, (236687/500000)⟩, ⟨39, true, (770739/1000000)⟩, ⟨37, true, (116993/500000)⟩, ⟨279, true, (223509/1000000)⟩, ⟨237, true, (34683/200000)⟩, ⟨359, true, (248077/1000000)⟩, ⟨78, true, (12487/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨239, true, (122481/250000)⟩, ⟨79, false, (236687/500000)⟩, ⟨39, true, (770739/1000000)⟩, ⟨37, true, (116993/500000)⟩, ⟨179, true, (241791/1000000)⟩, ⟨36, true, (100107/500000)⟩, ⟨26, true, (110903/1000000)⟩, ⟨67, true, (21163/200000)⟩, ⟨39, false, (10468752189/12600200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 10, 12, 13, 30, 46, 48, 51, 52, 55, 58, 59] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [11, 10, 4], ⟨139, true, (427791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [10, 13, 15, 7, 3, 1, 0], ⟨369, true, (64339/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,7, true⟩, [10, 0, 15, 7, 5, 3], ⟨67, false, (100937/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, false, (100937/1000000)⟩, ⟨369, true, (64339/125000)⟩, ⟨139, true, (427791/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hCQS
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 10) (u := 0) (low := (21163/200000)) (high := (100937/1000000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmppm
